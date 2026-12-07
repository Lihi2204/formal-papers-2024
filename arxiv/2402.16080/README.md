# Generalised Soft Finite Element Method for Elliptic Eigenvalue Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Generalised Soft Finite Element Method for Elliptic Eigenvalue Problems*
- **Author(s)**: Jipei Chen, Victor M. Calo, Quanling Deng
- **Copyright**: Copyright © 2024 Jipei Chen, Victor M. Calo, Quanling Deng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16080 (`arXiv:2402.16080v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical definitions, matrix constructions, exact eigenpair
lemmas, superconvergence theorems, stiffness reduction ratios, asymptotic limits, optimal
parameter characterizations, and the analytical linear monotonicity threshold in
`arXiv:2402.16080v1`. Every theorem is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Section 5 consists primarily of numerical
experiments, tables, and plots for higher-order (`p = 2, 3`), 2D, and variable-diffusion test
cases rather than formal theorem statements; its analytical linear monotonicity threshold
`η_{M,max} = 5 / 144` is formalized alongside the analytical results of Sections 2–4.

## Module Map

- `Papers.arxiv_2402_16080.ProblemAndMethods`: Continuous elliptic Dirichlet eigenvalue
  formulation (Equations (2.1)–(2.2)) on `TauCeti.W1p0`, exact 1D Laplace Dirichlet
  eigenpairs `(λ_j = j² π², u_j(x) = √2 sin(j π x))` in `H¹₀(0, 1)` with `L²`-orthonormality and
  variational identity, discrete Galerkin FEM, SoftFEM, GSFEM, SoftFEMBQ, and GSFEMBQ bilinear
  forms and generalized matrix eigenvalue problems (Equations (2.6)–(3.8)),
  parameter specializations (`η_K = 0`, `η_M = 0`, `α = 1`), interior row-sum lumping invariance
  (Remark 3.1), and alternative convex combination equivalence (Remark 3.3).
- `Papers.arxiv_2402_16080.UniformMesh1D`: Uniform 1D partition of `(0, 1)` into `N ≥ 2`
  elements (`h = 1 / N`), piecewise linear `P₁` Lagrange hat basis assembly of the stiffness
  matrix `K`, exact and 2-point Gauss–Legendre mass matrix `M = M_G`, diagonal 2-point
  Gauss–Lobatto mass matrix `M_L = h I`, and pentadiagonal interface jump-penalty matrices `S`
  and `S_g` (Equation (4.3)).
- `Papers.arxiv_2402_16080.SobolevAssembly1D`: Lifting of `P₁` Lagrange hat basis functions to
  `TauCeti.W1p0 volume unitIntervalOpens 2` (`H¹₀(0, 1)`), linear independence and discrete
  finite-element space `hatSpan1D`, piecewise-constant element gradients, jump-penalty bilinear
  forms on `hatSpan1D`, and Sobolev Galerkin assembly of `K`, `M`, `S`, and `S_g`.
- `Papers.arxiv_2402_16080.AnalyticalEigenpairs1D`: Closed-form discrete sine eigenpairs for
  GSFEM (Lemma 4.1), SoftFEMBQ (Lemma 4.6), and GSFEMBQ (Lemma 4.9), spectral completeness via
  DST-I orthogonality, and denominator and eigenvalue positivity across all parameter regimes.
- `Papers.arxiv_2402_16080.TrigTaylorBounds`: Inductive two-sided alternating Taylor polynomial
  enclosures for `Real.cos` and `Real.sin` on `[0, ∞)`.
- `Papers.arxiv_2402_16080.Superconvergence`: `O(h⁶)` relative eigenvalue superconvergence for
  GSFEM (Theorem 4.3, `< (1 / 3024) (j π h)⁶`) and SoftFEMBQ (Theorem 4.7,
  `< (1 / 1440) (j π h)⁶`), `O(h⁸)` relative eigenvalue superconvergence for GSFEMBQ
  (Theorem 4.10, `< (1 / 30240) (j π h)⁸`), and unique algebraic solution
  `(η_K, η_M, α) = (31 / 252, 23 / 3780, 26 / 21)` to the Taylor-coefficient cancellation system
  (Remark 4.11).
- `Papers.arxiv_2402_16080.StiffnessReduction`: Discrete condition numbers `σ_*`, finite-mesh
  stiffness reduction ratios `ρ_{gs}(h)`, `ρ_{sq}(h)`, `ρ_{gsq}(h)`, asymptotic limits
  `ρ_{gs,∞} = 17 / 10`, `ρ_{sq,∞} = 7 / 4`, `ρ_{gsq,∞} = 257 / 160` (`Filter.Tendsto`),
  asymptotic percentages, strict hierarchy `ρ_{s,∞} < ρ_{gs,∞} < ρ_{sq,∞}` (Remarks 4.5 & 4.8),
  the one-parameter `O(h⁶)` family `(η_K(α), η_M(α))` with maximal reduction `37 / 20` at
  `α = 0` (Remark 4.12), sharp analytical eigenvalue monotonicity threshold `η_{M,max} = 5 / 144`
  (Section 5.2.1), and concrete non-vacuity witnesses.

## Source Correspondence

| Source Reference (`gsFEM.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2.1 (Equations (2.1)–(2.2)) | `ellipticStiffnessForm`, `ellipticMassForm`, `IsVariationalEigenpair`, `exactEigenvalue1D`, `exactEigenfunction1D`, `exactEigenfunction1DW1p0`, `exactEigenfunction1DW1p0_isVariationalEigenpair`, `exactEigenfunction1DW1p0_orthonormal` |
| Section 2.2–2.3 (Equations (2.5)–(2.12)) | `IsGenEigenpair`, `ellipticMassBilin_galerkinStiffness_eq_gramMass`, `jumpPenaltyForm`, `softStiffnessForm`, `softStiffnessMatrix`, `isGenEigenpair_iff_variational` |
| Section 3.1–3.2 (Equations (3.1)–(3.8), Remarks 3.1, 3.3) | `scaledJumpPenaltyForm`, `gsfemMassForm`, `gsfemMassMatrix`, `softfembqMassMatrix`, `gsfembqMassMatrix`, `rowSum_gsfemMassMatrix_eq_of_rowSum_zero`, `altCombinationMassMatrix_eq_gsfembqMassMatrix` |
| Section 4 setup (Equations (4.2)–(4.3)) | `hatBasis1D`, `hatBasis1DW1p0`, `hatSpan1D`, `galerkinStiffness_hatBasis1DW1p0_eq_stiffnessMatrix1D`, `gramMass_hatBasis1DW1p0_eq_massMatrix1D`, `galerkinStiffness_jumpPenaltyBilin1D_eq`, `galerkinStiffness_scaledJumpPenaltyBilin1D_eq`, `stiffnessMatrix1D`, `massMatrix1D`, `gaussLegendreMassMatrix1D`, `gaussLobattoMassMatrix1D`, `jumpPenaltyMatrix1D`, `scaledJumpPenaltyMatrix1D`, `condNumber1D`, `stiffnessReductionRatio1D`, `stiffnessReductionPct1D` |
| Lemma 4.1 (Equation (4.4)) | `gsfemEigval1D`, `scaledSineMode1D`, `gsfem_isGenEigenpair_1d`, `gsfem_eigenvalue_mem_range` |
| Theorem 4.3 (Equation (4.5)) | `gsfemContinuousSymbol`, `gsfem_continuous_superconvergence`, `gsfem_eigenvalue_superconvergence` |
| Section 4.1 (`ρ_{gs}`, Remark 4.5) | `gsfemStiffnessReductionRatio1D`, `gsfemStiffnessReductionRatio1D_eq_ratio`, `tendsto_gsfemStiffnessReductionRatio1D`, `asymp_stiffness_reduction_summary` |
| Lemma 4.6 (Equation (4.9)) | `softfembqEigval1D`, `softfembq_isGenEigenpair_1d`, `softfembq_eigenvalue_mem_range` |
| Theorem 4.7 (Equation (4.10)) | `softfembqContinuousSymbol`, `softfembq_continuous_superconvergence`, `softfembq_eigenvalue_superconvergence` |
| Section 4.2 (`ρ_{sq}`, Remark 4.8) | `softfembqStiffnessReductionRatio1D`, `softfembqStiffnessReductionRatio1D_eq_ratio`, `tendsto_softfembqStiffnessReductionRatio1D`, `asymp_stiffness_reduction_summary` |
| Lemma 4.9 (Equation (4.14)) | `gsfembqEigval1D`, `gsfembq_isGenEigenpair_1d`, `gsfembq_eigenvalue_mem_range` |
| Theorem 4.10 (Equation (4.15)) | `gsfembqContinuousSymbol`, `gsfembq_continuous_superconvergence`, `gsfembq_eigenvalue_superconvergence` |
| Remarks 4.11–4.12 (`ρ_{gsq}`) | `gsfembq_taylor_optimal_params_iff`, `gsfembqStiffnessReductionRatio1D`, `gsfembqStiffnessReductionRatio1D_eq_ratio`, `tendsto_gsfembqStiffnessReductionRatio1D`, `remark411_identities`, `remark411AsympRatio_strictAntiOn` |
| Section 5.2.1 (`η_{M,max} = 5 / 144`) | `gsfemDispersionSymbol`, `gsfemDispersionSymbol_strictMonoOn`, `gsfemEigval1D_strictMono_of_le_threshold`, `not_monotone_gsfemDispersionSymbol_of_gt_threshold` |
