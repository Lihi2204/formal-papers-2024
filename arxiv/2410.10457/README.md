# Strong Solution and Approximation of Time-Dependent Radial Dunkl Processes with Multiplicative Noise (`arXiv:2410.10457v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Minh-Thang Do, Hoang-Long Ngo, and Dai Taguchi, *Strong solution and approximation of time-dependent radial Dunkl processes with multiplicative noise* (`arXiv:2410.10457v1`).

## Source & Attribution

- **Title**: *Strong solution and approximation of time-dependent radial Dunkl processes with multiplicative noise*
- **Author(s)**: Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi
- **Copyright**: Copyright © 2024 Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.10457 (`arXiv:2410.10457v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All paper declarations live strictly inside `namespace Papers.arxiv_2410_10457` across the modules in `Papers/arxiv_2410_10457/`.

### Reusable `PaperLib/` Modules

- `PaperLib.LinearAlgebra.RootSystem.EuclideanHarmonic`: Euclidean root systems, positive systems, open Weyl chambers, Weyl-group invariant multiplicity functions, Demazure–Dunkl harmonicity identities, implicit equation solvability on the open Weyl chamber, and explicit root systems of types $A_1$, $A_{d-1}$, and $B_d$.
- `PaperLib.Probability.StochasticCalculus.MultidimItoFormula.MultiChannelIto`: multi-channel Itô formulas ($C^2$, local $C^2$ on open sets, stopped, $\log$, and $x^r$), Burkholder–Davis–Gundy supremum and increment bounds for multi-Brownian Itô integrals, and Doléans-Dade stochastic exponential martingale properties.
- `PaperLib.Probability.StochasticDifferentialEquation.LipschitzSDE`: strong existence, pathwise uniqueness, and stopped-coincidence localization for finite-dimensional globally Lipschitz SDEs driven by independent Brownian motions.
- `PaperLib.Probability.StochasticDifferentialEquation.OneSidedSDE`: uniform $L^p$ supremum moment bounds and $L^p$ perturbation estimates for finite-dimensional SDEs with one-sided Lipschitz drift and bounded Lipschitz diffusion.

### Paper Modules (`Papers/arxiv_2410_10457/`)

| Module | Scope | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | Section 2 setup & deterministic drift estimates | `Assump1`, `fK`, `sigmaBar`, `gEps`, `fKEps`, `LK`, `pStar`, `IsRadialDunklSolution`, `HolderHalf` |
| `StrongSolution.lean` | Section 2 strong existence, uniqueness & positive moments | `IsTruncatedRadialDunklSolution`, `exists_truncatedRadialDunklSolution`, `truncatedRadialDunkl_moment_uniform`, `lyapunovFun`, `radialDunkl_unique`, `radialDunkl_moment_bound`, `theorem_Thm_1` |
| `Examples.lean` | Section 2 Examples 2.3–2.6, sharp repairs, counterexamples & non-vacuity | `example0_radialDunkl_assump1`, `example1_bessel_assump1`, `example1_cir_ito_sde`, `example2_typeA_assump1`, `example2_typeA_drift_coord`, `example3_typeB_assump1`, `example3_typeB_drift_coord`, `example3_wishart_ito_sde`, `nonvacuity_typeB2_high_pStar` |
| `NegativeMoments.lean` | Section 2 pointwise negative moments | `negative_moment_quad_var_bound`, `negative_moment_prod_le`, `theorem_Thm_negative_pointwise` |
| `NegativeMomentsSup.lean` | Section 2 supremum negative moments & $L^p$ increments | `theorem_Thm_negative_sup`, `theorem_Thm_negative`, `lemma_Lem_Kol_0` |
| `ThetaSchemeGeneral.lean` | Section 3 Assumption 2, $\theta$-scheme & error identity | `Assump2`, `gridStep`, `gridTime`, `implicitStepSol`, `thetaScheme`, `approxErr`, `approxErr_succ_ae`, `thetaScheme_mem_D`, `thetaScheme_memLp_two` |
| `ThetaSchemeBounds.lean` | Section 3 uniform constants & pointwise $L^2$ error | `thetaSchemePointwiseConst`, `thetaSchemeSupConst`, `thetaScheme_pointwise_sq_error_uniform`, `thetaScheme_pointwise_L2_error_uniform_div` |
| `ThetaSchemeTheorem.lean` | Section 3 martingale BDG supremum error & Theorem 3.2 | `thetaScheme_sup_sq_error_uniform`, `thetaScheme_sup_Icc_L2_error_uniform_div`, `theorem_main_3` |
| `NumericalSchemes.lean` | Section 4 Banach fixed point & parameterized lemmas | `truncatedImplicitIterate`, `existsUnique_and_geometric_truncatedImplicit_eq`, `assump2_radialDunkl`, `integral_norm_rg_fK_sq_le_of_bounds`, `lemma_Lem_app_X_of_bounds`, `lemma_Lem_theta_0_of_bounds` |
| `TruncatedSchemeError.lean` | Section 4 Lemmas 4.3, 4.4 & truncated error bounds | `lemma_Lem_app_X`, `lemma_Lem_theta_0`, `assump2_truncatedRadialDunkl`, `truncatedRadialDunkl_eq_radialDunkl_of_chamber_gt`, `truncatedRadialDunkl_rg_and_incr_bounds` |
| `ChamberProjection.lean` | Closed Weyl chamber projection & global coefficient extension | `closedWeylChamber`, `chamberProj`, `bProj`, `sigmaProj`, `assump1_proj`, `bProj_holder_all`, `sigmaProj_holder_all`, `pStar_le_pStar_sigmaProj`, `isRadialDunklSolution_proj` |
| `ChamberPerturbation.lean` | Truncated scheme $L^2$ bounds & projection perturbation | `thetaScheme_truncated_stronglyMeasurable`, `thetaScheme_truncated_memLp_two`, `truncatedScheme_proj_diff_sup_L2_le` |
| `MainTheorems.lean` | Section 4 main convergence theorems | `theorem_main_1`, `theorem_main_2`, `theorem_main_5` |

## Mapping to `arXiv:2410.10457v1`

| Source Item (`arXiv:2410.10457v1`) | Lean Declaration (`Papers.arxiv_2410_10457.*`) |
| --- | --- |
| Assumption 2.1 | `Assump1` |
| Theorem 2.2 & (3) | `theorem_Thm_1`, `radialDunkl_moment_bound` |
| Example 2.3 | `example0_radialDunkl_assump1` |
| Example 2.4 | `example1_bessel_assump1`, `example1_cir_ito_sde` |
| Example 2.5 | `example2_typeA_assump1`, `example2_typeA_drift_coord` |
| Example 2.6 | `example3_typeB_assump1`, `example3_typeB_drift_coord`, `example3_wishart_algebra`, `example3_wishart_ito_sde` |
| Theorem 2.7 & (19)–(20) | `theorem_Thm_negative_pointwise`, `theorem_Thm_negative_sup`, `theorem_Thm_negative` |
| Lemma 2.8 | `lemma_Lem_Kol_0` |
| Assumption 3.1 | `Assump2` |
| Theorem 3.2 | `theorem_main_3` |
| Theorem 4.1 | `theorem_main_1` |
| Equation (42) & Banach fixed-point rate (Section 4.2) | `existsUnique_truncatedImplicit_eq`, `norm_truncatedImplicit_sub_iterate_le`, `existsUnique_and_geometric_truncatedImplicit_eq` |
| Theorem 4.2 | `theorem_main_2` |
| Lemma 4.3 | `lemma_Lem_app_X` |
| Lemma 4.4 | `lemma_Lem_theta_0` |
| Theorem 4.5 | `theorem_main_5` |

## Formalization Notes

During formalization of `arXiv:2410.10457v1`, two minor issues in the compiled examples of Section 2 were identified, formalized as counterexamples under standard Lean axioms, and paired with sharp repaired statements, along with minor index and boundary adjustments in Theorem 3.2 and a chamber-restricted coefficient extension in Section 4:

1. **Uniform boundedness of $\lambda$ in Example 2.4 and Example 2.6**: Both examples state only $\int_0^T |\lambda(t)|\,dt < \infty$ for the linear drift $b(t, x) = \lambda(t) x$, yet assert that Assumption 2.1 holds; however, Assumption 2.1(i) requires a uniform-in-time spatial Lipschitz constant $L_b = \sup_{t \in [0, T]} |\lambda(t)| < \infty$. For $\lambda(t) = t^{-1/2}$ on $(0, 1]$ with $\lambda(0) = 0$, we have $\lambda \in L^1([0, 1])$ while Assumption 2.1(i) fails (`Papers.arxiv_2410_10457.erratum_example1_unbounded_lambda_not_assump1` and `Papers.arxiv_2410_10457.erratum_example3_unbounded_lambda_not_assump1`). Strengthening the integrability hypothesis on $\lambda$ to uniform boundedness $\sup_{t \in [0, T]} |\lambda(t)| < \infty$ restores Assumption 2.1 in full (`Papers.arxiv_2410_10457.example1_bessel_assump1`, `Papers.arxiv_2410_10457.example3_typeB_assump1`).
2. **Multiplicity constancy remark in Example 2.3**: The justification for Assumption 2.1(v) in Example 2.3 remarks that a multiplicity function $\mathbf{k}$ is constant on each irreducible root-system component $R^j$. For non-simply-laced irreducible root systems, the Weyl group has two root-length orbits, so a multiplicity function need not be constant on an irreducible component; `Papers.arxiv_2410_10457.erratum_example0_nonconstant_on_irreducible_B2` exhibits the irreducible $B_2$ root system with $k_1 = 1, k_2 = 2$. The conclusion Assumption 2.1(v) (the harmonicity identity) nevertheless holds unconditionally for any Weyl-group invariant multiplicity function via Weyl-orbit decomposition, as proved in `Papers.arxiv_2410_10457.example0_radialDunkl_assump1` (under the standing condition $k(\alpha) \ge 1/2$ for Assumption 2.1(iii)).
3. **Index range and step-size boundary adjustments in Theorem 3.2 (`Papers.arxiv_2410_10457.theorem_main_3`)**: In `arXiv:2410.10457v1`, the hypothesis of Theorem 3.2 writes $\sup_{\ell=1,\ldots,n} \mathbb{E}[|r^{(n)}(g, \ell)|^2] \le C (\Delta t)^3$, whereas $r^{(n)}(g, \ell)$ is defined over subintervals $[t_\ell, t_{\ell+1}]$ for $\ell = 0, \ldots, n-1$; the formalization uses the corresponding range $\ell < n$. Additionally, the conclusion of Theorem 3.2 omits the standing step-count restriction $n \ge T h_0^{-1}$ from Section 3; the formalization explicitly requires $1 \le n$ and the strict inequality `gridStep T n < h₀` ($n > T h_0^{-1}$), as required by Assumption 3.1(iv) (`Assump2.implicit_unique`, where $h \in (0, h_0)$) at $\theta = 0$.
4. **Chamber-restricted $1/2$-Hölder condition (Section 4, Equation (37) vs. Assumption 3.1(iii))**: In Section 4 (`HolderHalf`, Equation (37)), uniform $1/2$-Hölder time-continuity of $b(t, x)$ and $\sigma(t, x)$ is stated for $x \in \mathbb{W}$, whereas the general scheme analysis of Section 3 (`Assump2`, Assumption 3.1(iii)) assumes time-Hölder regularity for all $x, y \in \mathbb{R}^d$. To apply the Section 3 results faithfully with `HolderHalf` restricted to $x \in \mathbb{W}$ (without requiring any extra global time-Hölder assumption on $b, \sigma$ outside $\mathbb{W}$), the formalization introduces the nearest-point projection onto the closed Weyl chamber $\overline{\mathbb{W}}$ (`Papers.arxiv_2410_10457.chamberProj`) and extends the coefficients via $b'(t, x) = b(t, \Pi_{\overline{\mathbb{W}}}(x))$ and $\sigma'(t, x) = \sigma(t, \Pi_{\overline{\mathbb{W}}}(x))$. Spatial Lipschitz continuity of $b, \sigma$ upgrades `HolderHalf` on $\mathbb{W}$ to global $1/2$-Hölder time-continuity of $(b', \sigma')$ on all of $\mathbb{R}^d$ while preserving `Assump1`, `pStar`, and the solution $X$, giving `theorem_main_1` directly (since the chamber-valued scheme agrees with the projected scheme), `theorem_main_5` by event inclusion, and `theorem_main_2` via the $O(n^{-1/2})$ $L^2$-supremum perturbation bound `Papers.arxiv_2410_10457.truncatedScheme_proj_diff_sup_L2_le`.
