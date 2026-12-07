# Distributionally Robust Regret Minimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eilyan Bitar, *Distributionally Robust Regret Minimization* (`arXiv:2412.15406v1`).

## Source & Attribution

- **Title**: *Distributionally Robust Regret Minimization*
- **Author(s)**: Eilyan Bitar
- **Copyright**: Copyright © 2024 Eilyan Bitar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.15406 (`arXiv:2412.15406v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All definitions, theorems, corollaries, and remarks from `arXiv:2412.15406v1` are formalized inside `namespace Papers.arxiv_2412_15406` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Core Objects (`Defs.lean`)**:
   - Arbitrary norms on $\mathbb{R}^n$ modeled via a finite-dimensional real normed space $W$ linearly equivalent to `Fin n → ℝ` (`e : W ≃ₗ[ℝ] (Fin n → ℝ)`), with dual norm `dualNorm e x = sup { (e w)ᵀ x | ‖w‖ ≤ 1 }`, attainment on the closed unit ball, subadditivity, positive homogeneity, and the Fenchel conjugate of $\lambda \|\cdot\|$.
   - Support function `supportFun X y` and ex-post regret `regret X x w = wᵀ x - inf_{y ∈ X} wᵀ y`, together with its supremum representation `sup_{y ∈ X} wᵀ (x - y)`, nonnegativity, convexity, Lipschitz continuity, and integrability on nonempty compact feasible sets $\mathcal{X} \subseteq \mathbb{R}^n$.
   - Finite-first-moment Borel probability measures `FiniteFirstMomentMeasures`, type-1 Wasserstein distance `wassersteinOneDist` (backed by `TauCeti.wassersteinEDist 1`), ambiguity ball `wassersteinBall P₀ r`, zero-radius singleton collapse, extended-real expectation `erealExpectation`, and Conditional Value-at-Risk `cvar`.
2. **Strong Duality (`StrongDuality.lean`)**:
   - Weak duality (`erealExpectation_le_wassersteinDualValue`, `iSup_erealExpectation_le_iInf_wassersteinDualValue`) and Gao--Kleywegt strong duality (`strong_duality`, Theorem 1) for type-1 Wasserstein ambiguity balls of positive radius $r > 0$ and arbitrary Borel-measurable $P_0$-integrable functions $f : W \to \mathbb{R}$.
3. **Worst-Case Expected Regret & DRO Comparison (`ExpectedRegret.lean`)**:
   - Worst-case expected regret identity `worstCaseExpectedRegret_eq` and optimal solution equivalence `isMinOn_worstCaseExpectedRegret_iff` (Theorem 2), showing that type-1 Wasserstein ambiguity induces the regularizer $r \sup_{v \in \mathcal{X}} \|x - v\|_*$.
   - Exact Lipschitz-modulus characterization `isLeast_lipschitzWith_regret` and smallest enclosing dual-norm ball radius `isLeast_enclosing_dualNormBall_radius` (Remark 1), plus norm-bounded worst-case regret interpolation `sSup_regret_closedBall_eq_supDualNormDist` and `drroReducedObj_eq_interpolation` (Remark 2).
   - Worst-case expected cost reformulation `worstCaseExpectedCost_eq` (Section 2.3) and concrete analysis of the two-dimensional unit disk around $(1, 1)$ under $\ell_1$-Wasserstein ambiguity (`fig1Disk`, Figure 1).
4. **Tractable Reformulations (`TractableReformulations.lean`)**:
   - Convex-hull V-representation epigraph reformulation (`supDualNormDist_convexHull_range`, `sInf_drroReducedObj_eq_sInf_vRepEpigraphSet`, `isMinOn_drroReducedObj_iff_isMinOn_vRepEpigraphSet`).
   - $\ell_\infty$ dual-norm identification for $\ell_1^n$ (`dualNorm_piLp_one_eq_norm_toLp_top`), componentwise maximum representation (`sup_norm_toLp_top_sub_eq_iSup`), and support-function epigraph reformulation (`sInf_drroReducedObj_eq_sInf_supportEpigraphSet`, `isMinOn_drroReducedObj_iff_isMinOn_supportEpigraphSet`, Corollary 1).
5. **Worst-Case CVaR of Regret (`WorstCaseCVaR.lean`)**:
   - Convexity of CVaR and worst-case CVaR of regret in the decision variable $x$ (`convexOn_cvar_regret`, `convexOn_worstCaseCvarRegret`), reduction to expected regret at $\alpha = 0$ (`cvar_zero_regret_eq_integral`, `worstCaseCvarRegret_zero_eq`), worst-case CVaR of regret identity `worstCaseCvarRegret_eq` (Theorem 3), and optimal value / minimizer equivalence for the reduced problem (`sInf_worstCaseCvarRegret_eq_sInf_cvarReducedObj`, `isMinOn_worstCaseCvarRegret_iff_isMinOn_cvarReducedObj`, Remark 3).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_15406.lean` | Root export | Re-exports all five formalization modules |
| `Papers/arxiv_2412_15406/Defs.lean` | Sections 1.3, 2.1, 3 | `dualNorm`, `fenchelConjugate_mul_norm_eq`, `supportFun`, `regret`, `supDualNormDist`, `lipschitzWith_regret`, `FiniteFirstMomentMeasures`, `wassersteinOneDist`, `wassersteinBall`, `cvar`, `cvar_eq_rvExpectedShortfall` |
| `Papers/arxiv_2412_15406/StrongDuality.lean` | Section 2.1 (Theorem 1) | `dualInner`, `wassersteinDualValue`, `erealExpectation_le_wassersteinDualValue`, `strong_duality`, `strong_duality_dirac_zero_id` |
| `Papers/arxiv_2412_15406/ExpectedRegret.lean` | Sections 2.1, 2.3 (Theorem 2, Remarks 1–2, Fig. 1) | `dualInner_regret_eq`, `worstCaseExpectedRegret_eq`, `isMinOn_worstCaseExpectedRegret_iff`, `isLeast_lipschitzWith_regret`, `isLeast_enclosing_dualNormBall_radius`, `sSup_regret_closedBall_eq_supDualNormDist`, `worstCaseExpectedCost_eq`, `fig1Disk`, `isMinOn_supDualNormDist_piLp_one_fig1Disk` |
| `Papers/arxiv_2412_15406/TractableReformulations.lean` | Section 2.2 (Corollary 1) | `supDualNormDist_convexHull_range`, `sInf_drroReducedObj_eq_sInf_vRepEpigraphSet`, `isMinOn_drroReducedObj_iff_isMinOn_vRepEpigraphSet`, `dualNorm_piLp_one_eq_norm_toLp_top`, `sup_norm_toLp_top_sub_eq_iSup`, `sInf_drroReducedObj_eq_sInf_supportEpigraphSet`, `isMinOn_drroReducedObj_iff_isMinOn_supportEpigraphSet` |
| `Papers/arxiv_2412_15406/WorstCaseCVaR.lean` | Section 3 (Theorem 3, Remark 3) | `cvar_zero_regret_eq_integral`, `convexOn_cvar_regret`, `convexOn_worstCaseCvarRegret`, `dualInner_posPart_regret_eq`, `worstCaseCvarRegret_eq`, `sInf_worstCaseCvarRegret_eq_sInf_cvarReducedObj`, `isMinOn_worstCaseCvarRegret_iff_isMinOn_cvarReducedObj`, `worstCaseCvarRegret_zero_eq` |
