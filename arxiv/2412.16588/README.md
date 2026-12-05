# Kernel Methods for the Approximation of the Eigenfunctions of the Koopman Operator (`arXiv:2412.16588`)

## Formalization Notes

All line citations below refer to the compiled manuscript `main_122024.tex` (`arXiv:2412.16588v1`, up to `\end{document}` at line 1108). Each statement discrepancy below is accompanied by a formal counterexample theorem proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2412_16588`.

---

### 1. Section 4, Theorem 5 (`main_122024.tex:589-615`)

### Source statement
Theorem 5 (`main_122024.tex:589-615`, referencing Eq. (24) at `L594`, Eq. (25) at `L598`, and Eq. (26) at `L607`) assumes that $x_e$ is a hyperbolic equilibrium of $\dot{x} = f(x)$ with $f \in C^m(\Omega, \mathbb{R}^d)$ for an integer $m \ge 1$ on an open neighborhood $\Omega \ni x_e$, fixes $w \in \mathbb{R}^d$ (the §2.2 left eigenvector of $Df(x_e)$ for a simple real eigenvalue $\lambda$), and considers the PDE
$$Dh(x) := \nabla h(x) \cdot f(x) - \lambda h(x) = -w^\top G(x), \qquad x \in \Omega,$$
with boundary conditions $h(x_e) = 0$ and $\nabla h(x_e) = 0$. It concludes that:
1. $h \in W_2^{m+1}(\Omega)$; and
2. there exist constants $C_D, C_0, C'_0 > 0$ and $p, q, r \in [1, \infty]$ such that
   $$\|h\|_{L_p(\Omega)} \le C_D \|Dh\|_{L_q(\Omega)} + C_0 |h(x_e)| + C'_0 \|\nabla h(x_e)\|_{\ell^r}.$$

### Discrepancy analysis and formal counterexamples
All standing and local hypotheses of Theorem 5 are jointly satisfiable on non-degenerate nonlinear systems with $G \neq 0$ and $h \in W_2^{m+1}(\Omega)$ for all $m \ge 1$ (verified by `Papers.arxiv_2412_16588.theorem_stability_validity_hypotheses_nonvacuous` in `Papers/arxiv_2412_16588/StabilityRefutation.lean`). However, both claimed conclusions fail in general under those hypotheses, and the paper's proof (`main_122024.tex:617-665`) relies on elliptic PDE regularity (`Step 2`, `L632-642`) even though $D$ is a first-order transport operator:

1. **Failure of Sobolev regularity ($h \in W_2^{m+1}(\Omega)$)**:
   - **1D nonlinear $C^1$ system (`m = 1`)**: For $\Omega = (-1, 1)$, $f(x) = x + x\sqrt{|x|} \in C^1(\mathbb{R})$ (with hyperbolic equilibrium $x_e = 0$, $Df(0) = 1$, $\lambda = 1$, $w = 1$, and nonzero nonlinear part $G$), the $C^1$ function $h(x) = x / (1 + \sqrt{|x|})^2 - x$ satisfies $h(0) = 0$, $h'(0) = 0$, and $Dh(x) = -G(x)$ everywhere on $\Omega$, yet $h''(x) = -\frac{3}{2} x^{-1/2}(1 + \sqrt{x})^{-4} \notin L^2(0, 1)$, so $h \notin W_2^2(\Omega)$. Formalized in `Papers.arxiv_2412_16588.theorem_stability_validity_false_regularity_c1_1d`.
   - **2D smooth $C^\infty$ system (`∀ m ≥ 1`)**: For $\Omega = B_1(0) \subset \mathbb{R}^2$, $f(x_1, x_2) = (2 x_1, 3 x_2)$, $x_e = 0$, $\lambda = 3$, and $w = (0, 1)$, the function $h(x_1, x_2) = |x_1|^{3/2} \in C^1(\mathbb{R}^2)$ satisfies $h(0) = 0$, $\nabla h(0) = 0$, and $Dh(x) = 0 = -w^\top G(x)$ everywhere, yet $\partial_1^2 h(x) = \frac{3}{4} x_1^{-1/2}$ on $(0, 1/2) \times (-1/2, 1/2)$ is not square-integrable, so $h \notin W_2^{m+1}(\Omega)$ for every $m \ge 1$. Formalized in `Papers.arxiv_2412_16588.theorem_stability_validity_false_regularity_smooth_2d` (combined in `Papers.arxiv_2412_16588.theorem_stability_validity_false_regularity`).

2. **Failure of the stability bound (Eq. (26))**:
   - **Operator-level failure**: On $d = 1$, $\Omega = (-1, 1)$, $f(x) = x$, $x_e = 0$, $\lambda = 1$, and $w = 1$, the smooth family $h_\varepsilon(x) = x^3 / (\varepsilon^2 + x^2) \in C^\infty(\mathbb{R}) \cap W_2^{m+1}(\Omega)$ satisfies $h_\varepsilon(0) = h'_\varepsilon(0) = 0$ and $\|D h_\varepsilon\|_{L^\infty(\Omega)} \le \varepsilon$ while $\|h_\varepsilon\|_{L^p(\Omega)} \ge 1/32$ for every $\varepsilon \in (0, 1/2]$ and $p \in [1, \infty]$. Thus for every $m \ge 1$, all $p, q \in [1, \infty]$, and all $C_D, C_0, C'_0 > 0$, choosing $\varepsilon = \min(1/2, 1/(128 C_D))$ violates Eq. (26) (because linear modes along the eigendirection lie in $\ker D$). Formalized in `Papers.arxiv_2412_16588.theorem_stability_validity_false_operator_bound`.
   - **Single-solution failure (even with solution-dependent constants)**: On $d = 2$, $\Omega = B_1(0)$, $f(x_1, x_2) = (x_1, 2 x_2)$, $x_e = 0$, $\lambda = 2$, and $w = (0, 1)$, the single fixed $C^\infty$ solution $h(x_1, x_2) = x_1^2 \in W_2^{m+1}(\Omega)$ satisfies $h(0) = 0$, $\nabla h(0) = 0$, and $Dh = 0 = -w^\top G$ everywhere, so the right-hand side of Eq. (26) is $0$ while $\|h\|_{L^p(\Omega)} > 0$ for all $p, q, r \in [1, \infty]$ and all $C_D, C_0, C'_0 > 0$ (because resonant monomials in $\ker D$ vanish at $0$ to order $2$). Formalized in `Papers.arxiv_2412_16588.theorem_stability_validity_false_single_solution`.

3. **Simultaneous literal refutation**: `Papers.arxiv_2412_16588.theorem_stability_validity_refuted` exhibits a single 2D $C^\infty$ system satisfying all standing and local hypotheses of Theorem 5 for all $m \ge 1$ such that both $h \notin W_2^{m+1}(\Omega)$ for all $m \ge 1$ and the stability inequality Eq. (26) fails for all $p, q, r \in [1, \infty]$ and all $C_D, C_0, C'_0 > 0$.

### Downstream impact
Section 4 Theorem 6 (`main_122024.tex:714-724`) explicitly assumes Theorem 5 ("Assume that Theorem 5 holds...") and substitutes Eq. (26) into its final bound at `L771`; its proof also writes $Dh_\lambda \in W_2^{m+1}(\Omega)$ at `L747` when $f \in C^m$ and $h_\lambda \in W_2^{m+1}$ only guarantee $Dh_\lambda \in W_2^m(\Omega)$ unless $f$ has $m+1$ derivatives. The ensuing remark (`main_122024.tex:781-783`) discusses choosing $q$ in Eq. (26) for Theorem 6. Because both items depend strictly on Theorem 5 and cannot be repaired without fundamentally altering the PDE assumptions (for instance adding spectral non-resonance / transversality conditions and finite-Taylor-jet elimination of $\ker D$), Theorem 6 and the `L781-783` remark are omitted from the Lean formalization without conditional wrappers.

---

### 2. Section 3.1, Kernel Examples (6) and (7) (`main_122024.tex:467-468`)

### Example (6): Triangular kernel (`main_122024.tex:467`)
- **Source statement**: `main_122024.tex:467` lists `(6) triangular kernel: k(x,y) = \max\{0, 1 - \|x - y\|_2^2 / \sigma\}, with \sigma > 0` among reproducing kernels on a compact domain $\mathcal{X} \subset \mathbb{R}^n$.
- **Note**: With the squared norm $\|x - y\|_2^2$, this kernel is not positive semidefinite even on $[0, 1] \subset \mathbb{R}$: for $\sigma = 1$, nodes $(0, 1/2, 1)$ and weights $(2, -3, 2)$ give quadratic form $-1 < 0$ (`Papers.arxiv_2412_16588.not_posSemidef_triangularSqKernel`), and on $\mathbb{R}$ for every $\sigma > 0$, nodes $(0, \sqrt{\sigma}/2, \sqrt{\sigma})$ and weights $(2, -3, 2)$ give $-1 < 0$ (`Papers.arxiv_2412_16588.not_posSemidef_triangularSqKernel_real`).
- **Formalization**: Replacing $\|x - y\|_2^2$ by $|x - y|$ in dimension $1$ gives the positive-semidefinite 1D triangular (tent) kernel `TauCeti.tentKernel σ (x - y)` (`max 0 (1 - |x - y| / σ)` for $\sigma > 0$), proved positive semidefinite via `TauCeti.isPositiveDefiniteSub_tentKernel` and `TauCeti.IsPositiveDefiniteSub.posSemidef` (`Papers.arxiv_2412_16588.posSemidef_tentKernel`, `Papers.arxiv_2412_16588.posSemidef_triangularKernel1D`).

### Example (7): Locally periodic kernel (`main_122024.tex:468`)
- **Source statement**: `main_122024.tex:468` lists `(7) locally periodic kernel: k(x,y) = \sigma^2 e^{-2 \sin^2(\pi \|x - y\|_2 / p) / \ell^2} e^{-\|x - y\|_2^2 / (2\ell^2)}, with \sigma, \ell, p > 0` on a compact domain $\mathcal{X} \subset \mathbb{R}^n$.
- **Note**: In dimension $1$ (`V = ℝ`), `locallyPeriodicKernel` is unconditionally positive semidefinite (`Papers.arxiv_2412_16588.posSemidef_locallyPeriodicKernel_real`). In every dimension $n \ge 2$, however, inserting the Euclidean norm $\|x - y\|_2$ inside $\sin^2$ fails positive semidefiniteness even on the compact box $[-1/4, 1/4]^2$: for $\sigma = \ell = 1$ and $p = 1/4$, the 5 nodes $(0,0), (\pm 1/4, 0), (0, \pm 1/4)$ with weights $(-2, 1, 1, 1, 1)$ yield a strictly negative quadratic form (`Papers.arxiv_2412_16588.not_posSemidef_locallyPeriodicKernel_box`, `Papers.arxiv_2412_16588.not_posSemidef_locallyPeriodicKernel_plane`, `Papers.arxiv_2412_16588.not_posSemidef_locallyPeriodicKernel_euclidean`).

---

### 3. Section 5.4, 3D Gradient System Numerical Values (`main_122024.tex:1034`)

For the §5.4 system $\dot{x} = -\nabla V(x)$ with $V(x) = x^\top P x + \exp(-(x_1 - x_2)^2)$ (`main_122024.tex:1026-1034`):
1. **Jacobian eigenvalues at the origin (`main_122024.tex:1034`)**: The text states that the Jacobian matrix at $x = 0$ has eigenvalues $3.70$, $-0.29$, and $-0.81$. The exact characteristic polynomial of $Df(0) = -D^2 V(0)$ is $X^3 - \frac{13}{5} X^2 - \frac{191}{50} X - \frac{483}{500}$ (`Papers.arxiv_2412_16588.grad3DField_charpoly_zero`), whose true real roots lie in $(-0.76, -0.75)$, $(-0.35, -0.34)$, and $(3.70, 3.71)$ (`Papers.arxiv_2412_16588.grad3DField_zero_roots_isolated`). In particular, $-0.29$ and $-0.81$ are not roots (`Papers.arxiv_2412_16588.grad3D_claimed_neg_eigs_not_roots`).
2. **Claimed minima of $V$ (`main_122024.tex:1034`)**: The text reports two stable minima at $(0.90, -0.73, 0.14)$ and $(-0.90, 0.73, 0.14)$. Because $V$ is even (`grad3DV (-x) = grad3DV x`, `Papers.arxiv_2412_16588.grad3DV_even`), minima occur in antipodal pairs $\pm x^\star$: the second point is not the negative of the first, `grad3DV (0.90, -0.73, -0.14) = grad3DV (-0.90, 0.73, 0.14) < grad3DV (0.90, -0.73, 0.14)`, and $\nabla V$ is nonzero at both claimed points (`Papers.arxiv_2412_16588.grad3D_claimed_minima_discrepancy`).

## Source & Attribution

- **Title**: *Kernel Methods for the Approximation of the Eigenfunctions of the Koopman Operator*
- **Author(s)**: Jonghyeon Lee, Boumediene Hamzi, Boya Hou, Houman Owhadi, Gabriele Santin, Umesh Vaidya
- **Copyright**: Copyright © 2024 Jonghyeon Lee, Boumediene Hamzi, Boya Hou, Houman Owhadi, Gabriele Santin, Umesh Vaidya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.16588 (`arXiv:2412.16588v1`); DOI: https://doi.org/10.1016/j.physd.2025.134662
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Formalization Scope

This directory formalizes the compiled LaTeX source `main_122024.tex` (`arXiv:2412.16588v1`, up to `\end{document}` at line 1108; the uncompiled orphan `examples.tex` and `%`-commented passages are outside the compiled manuscript) inside `namespace Papers.arxiv_2412_16588`.

- **Axiom profile**: Every declaration across all Lean modules compiles with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or conjectured hypotheses.
- **Formalization scope (Theorem 5 refuted; Sections 2, 3, and 5 formalized)**:
  - **Sections 2, 3.1, 3.2, and 5** are formalized in full on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (Koopman operators and generators, open eigenfunctions, linear-nonlinear PDE decompositions, RKHS foundations, Gaussian-process optimal recovery and representer formulas, PDE collocation and Tikhonov regularization, and all four Section 5 dynamical systems and Gaussian kernels). Empirical numerical plots in Figures 1–6 and the external GitHub code link in Section 6 carry no formal mathematical claims beyond the system definitions, eigenfunction verifications, equilibrium/stability properties, and kernel positive definiteness formalized in `Examples.lean`.
  - **Section 4 Theorem 5** is **formally refuted** under all standing and local hypotheses under standard Lean axioms (together with a standing-hypothesis non-vacuity proof); strictly dependent downstream **Theorem 6** and its ensuing remark (`L781-783`) are omitted without conditional wrappers (see `## Refuted Key Results` below and `## Formalization Notes`).
  - **Section 3.1 Examples (6)–(7)** and **Section 5.4 numerical values** have formal counterexamples and repairs logged in `## Formalization Notes`.

---

## Refuted Key Results

- **Theorem 5 (Validity of Stability and Smoothness Assumptions)** (`main_122024.tex:589-615`, Eq. (24)–(26), `arXiv:2412.16588v1`) is refuted under standard Lean axioms by `Papers.arxiv_2412_16588.theorem_stability_validity_refuted`: there exists a $C^\infty$ 2D system with a hyperbolic equilibrium satisfying all standing and local hypotheses of Theorem 5 for all $m \ge 1$, yet both $h \notin W_2^{m+1}(\Omega)$ (`TauCeti.Wkp`) for all $m \ge 1$ and the stability inequality Eq. (26) fails for all $p, q, r \in [1, \infty]$ and $C_D, C_0, C'_0 > 0$. Joint non-vacuity of all standing and local hypotheses (with nonzero `nonlinearPart` and $h \in W_2^{m+1}(\Omega)$ for all $m \ge 1$) is verified on a 2D nonlinear ODE by `Papers.arxiv_2412_16588.theorem_stability_validity_hypotheses_nonvacuous` (see `## Formalization Notes`).
- **Component stability-bound refutations (Eq. (26))**: `Papers.arxiv_2412_16588.theorem_stability_validity_false_operator_bound` (1D smooth family violating the operator stability bound for all $m \ge 1$, $p, q \in [1, \infty]$, and $C_D, C_0, C'_0 > 0$) and `Papers.arxiv_2412_16588.theorem_stability_validity_false_single_solution` (2D $C^\infty$ single fixed solution violating Eq. (26) even with solution-dependent constants).
- **Component Sobolev-regularity refutations ($h \in W_2^{m+1}(\Omega)$)**: `Papers.arxiv_2412_16588.theorem_stability_validity_false_regularity_c1_1d` (1D $C^1$ nonlinear ODE at $m = 1$), `Papers.arxiv_2412_16588.theorem_stability_validity_false_regularity_smooth_2d` (2D $C^\infty$ ODE for all $m \ge 1$), and `Papers.arxiv_2412_16588.theorem_stability_validity_false_regularity` (combined disproof; see `## Formalization Notes`, alongside counterexamples and repairs for §3.1 Examples (6)–(7) and §5.4 numerical discrepancies).

Downstream results not formalized (depend on refuted Theorem 5): Theorem 6 (`main_122024.tex:714-724`) and the immediately following remark (`main_122024.tex:781-783`).

---

## Module Architecture

| Module | Paper Section(s) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_16588.lean` | Umbrella | Re-exports all 7 submodules of `Papers.arxiv_2412_16588` |
| `Papers/arxiv_2412_16588/Defs.lean` | §2.1–§2.2, §3.1, §4 (`L216-600`) | `IsKoopmanEigenfunction`, `IsOpenKoopmanEigenfunction`, `IsOpenKoopmanEigenfunctionReal`, `linearPart`, `nonlinearPart`, `IsHyperbolicEquilibrium`, `koopmanDiffOp`, `IsLeftEigenvector`, `IsPaperRKHS` |
| `Papers/arxiv_2412_16588/Koopman.lean` | §2.1–§2.2 (`L216-340`) | `koopmanOp_continuous`, `koopmanOp_zero`, `koopmanOp_add_time`, `koopmanLinearMap_add_time`, `hasDerivAt_koopmanOp_pde`, `koopmanLieDeriv_koopmanOp`, `tendsto_koopmanLieDeriv_quotient`, `isKoopmanEigenfunction_iff_pde`, `isKoopmanEigenfunctionReal_iff_pde`, `isOpenKoopmanEigenfunction_implies_pde`, `isOpenKoopmanEigenfunction_of_pde`, `eigenDecomp_pde_iff`, `linearSystem_eigenfunction`, `exists_eigenDecomp_of_pde`, `koopman_nonvacuous_example` |
| `Papers/arxiv_2412_16588/RKHS.lean` | §3.1 (`L435-494`) | `paperRKHS_of_rkhs`, `rkhs_of_paperRKHS`, `prop1_unique`, `prop1_symm`, `prop1_posSemidef`, `posSemidef_constKernel`, `posSemidef_linearKernel`, `posSemidef_polyKernel`, `posSemidef_laplaceKernel`, `posSemidef_gaussianKernel`, `not_posSemidef_triangularSqKernel`, `posSemidef_tentKernel`, `posSemidef_triangularKernel1D`, `posSemidef_locallyPeriodicKernel_real`, `not_posSemidef_locallyPeriodicKernel_euclidean`, `thm1_moore_aronszajn`, `thm1_converse_of_bounded_eval`, `thm4_feature_map` |
| `Papers/arxiv_2412_16588/GaussianRecovery.lean` | §3.1 (`L500-531`) | `minNorm_of_linearFunctionals`, `existsUnique_minNorm_of_linearFunctionals`, `existsUnique_minNorm_covarianceRKHS`, `covarianceRKHSEmb_minNorm_eq`, `condExp_dual_pairing_representer`, `condExp_banach_representer`, `condDistrib_dual_pairing_gaussian`, `optimalRecovery_eq_gaussianCondMean`, `condExp_banach_eq_optimalRecovery`, `gpPosteriorMean_eq_minNormInterpolant`, `exists_gaussianRecovery_witness` |
| `Papers/arxiv_2412_16588/Collocation.lean` | §3.2 (`L544-585`) | `continuous_dirDeriv_of_differentiableAt`, `dirDerivCLM`, `collocFunctionals`, `collocTarget`, `collocFeasible_iff`, `collocGramMatrix`, `collocCrossVec`, `collocExact_existsUnique`, `collocExact_apply`, `collocRegObjective`, `collocRegSolution`, `collocRegSolution_apply`, `collocRegSolution_isUniqueMin`, `colloc_nonvacuous_witness` |
| `Papers/arxiv_2412_16588/StabilityRefutation.lean` | §4 (`L589-665`) | `theorem_stability_validity_hypotheses_nonvacuous`, `theorem_stability_validity_false_operator_bound`, `theorem_stability_validity_false_single_solution`, `theorem_stability_validity_false_regularity_c1_1d`, `theorem_stability_validity_false_regularity_smooth_2d`, `theorem_stability_validity_false_regularity`, `theorem_stability_validity_refuted` |
| `Papers/arxiv_2412_16588/Examples.lean` | §5.1–§5.4 (`L811-1051`) | `ex1Field`, `ex1Phi1_koopmanLieDeriv`, `ex1Phi2_koopmanLieDeriv`, `ex1H1_decomp`, `ex1H2_decomp`, `ex2Field`, `ex2Phi1_koopmanLieDeriv`, `ex2Phi2_koopmanLieDeriv`, `ex2H1_decomp`, `ex2H2_decomp`, `duffingField`, `duffingField_eq_zero_iff`, `duffingField_hyperbolic_zero`, `duffingField_stable_pm_one`, `grad3DP_posDef`, `grad3DV_even`, `grad3DV_coercive`, `grad3DField_hyperbolic_zero`, `grad3D_claimed_neg_eigs_not_roots`, `grad3D_claimed_minima_discrepancy` |

## Upstream Carrier Reuse

- **Dynamical systems, linear algebra, and calculus**: `_root_.Flow` (`Mathlib.Dynamics.Flow`), `Dynamics.Semigroup.koopmanOp` and `Dynamics.Semigroup.koopmanLinearMap` (`PaperLib.Dynamics.Semigroup.Koopman`), `Dynamics.IsFlowOf` and `Dynamics.orbitalDeriv_eq_inner_gradient` (`PaperLib.Dynamics.TransientCenter.Basic`), `Dynamics.koopmanLieDeriv` (`PaperLib.Dynamics.KoopmanOperator.Galerkin`), `Dynamics.Flow.IsKoopmanEigenfunction` (`PaperLib.Dynamics.Flow.KoopmanLinearization`), `Module.End.IsSimpleEigenvalue` (`PaperLib.LinearAlgebra.Eigenspace.Defective`), `gradient` / `HasGradientAt`, `EuclideanSpace ℝ (Fin d)`, `Matrix.charpoly`.
- **Reproducing kernels and positive definiteness**: `RKHS` (`Mathlib.Analysis.InnerProductSpace.Reproducing`), `TauCeti.posSemidef_feature_rkhs_tfae` (`PaperLib.Analysis.PositiveDefinite.Aronszajn`), `RKHS.polyKernel` and `RKHS.posSemidef_polyKernel` (`PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge`), `TauCeti.tentKernel` and `TauCeti.isPositiveDefiniteSub_tentKernel` (`PaperLib.Analysis.Bochner.PolyaCriterion`), `TauCeti.IsPositiveDefiniteSub.posSemidef` (`TauCeti.Analysis.PositiveDefinite.AddGroup`), `Matrix.PosSemidef.real_exp` (`PaperLib.Analysis.PositiveDefinite.AnalyticClosure`), `RadialBasis.sqExpKernel` (`PaperLib.NumericalAnalysis.Approximation.GaussianRBF`), `Matrix.posSemidef_rexp_neg_mul_norm` (`PaperLib.NumericalAnalysis.Approximation.ExponentialKernel`), `ProbabilityTheory.anisoSquaredExpKernel` and `ProbabilityTheory.isStrictlyPosDef_anisoSquaredExpKernel` (`PaperLib.Statistics.GaussianProcess.SquaredExponential`).
- **Gaussian processes and Sobolev spaces**: `ProbabilityTheory.CovarianceRKHS` (`PaperLib.Probability.Distributions.CovarianceRKHS`), `TauCeti.Probability.condDistrib_multivariateGaussian` and `HasLaw.indepFun_gaussianResidual` (`TauCeti.Probability.Distributions.Gaussian.Conditional.Basic`), `gpPosteriorMean` (`PaperLib.Statistics.GaussianProcess.Posterior`), and `TauCeti.Wkp` (`TauCeti.Analysis.Sobolev.Wkp.*`).

## Build Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2412_16588
lake exe axioms --module Papers.arxiv_2412_16588
```
