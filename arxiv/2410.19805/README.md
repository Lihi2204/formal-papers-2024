# The Distance Between the Perturbation of a Convex Function and its $\Gamma$-regularization (`arXiv:2410.19805v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical discrepancies or statement discrepancies were found in Definition 1.2 or Theorem 2.1 of Zichang Liu, *The Distance Between the Perturbation of a Convex Function and its $\Gamma$-regularization* (`arXiv:2410.19805v1`).

### Notes on Source Scope and Representation

- **Section 1, Theorem 1.1 (`\label{thm1}`, `main.tex` lines 178–181)**: This theorem is an informal summary of a result of Lachand-Robert and Peletier (2001) introduced with unstated *"further technical assumptions on the function $f$"* (and the bibliography lists the journal volume as `2` rather than `18`). Because the auxiliary hypotheses are omitted in the source preprint and the result is neither proved nor used in Section 2, it is outside the scope of this formalization.
- **Section 2, Theorem 2.1 (`main.tex` lines 202–206)**: Because `(u_t(0) - (u_t)^{**}(0)) / (t \phi(t))` can diverge to `+\infty` when `\phi(t)` decays much faster than the regularized modulus `\tilde{\phi}(t)`, `exists_smooth_strictConvex_perturbation_gap` expresses `\liminf_{t \searrow 0} ... > 0` using `EReal`-valued `Filter.liminf`, accompanied by the quantitative bound `exists_smooth_strictConvex_perturbation_eventually_ge` proving `(u_t(0) - (u_t)^{**}(0)) / (t \phi(t)) \ge 1 / 2` for all sufficiently small `t > 0`.

## Source & Attribution

- **Title**: *The Distance Between the Perturbation of a Convex Function and its $\Gamma$-regularization*
- **Author(s)**: Zichang Liu
- **Copyright**: Copyright © 2024 Zichang Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.19805 (`arXiv:2410.19805v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This repository formalizes the mathematical contributions of Zichang Liu's paper *The Distance Between the Perturbation of a Convex Function and its $\Gamma$-regularization* (`arXiv:2410.19805v1`) in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

- **Definition 1.2**: $\Gamma$-regularization $u^{**}$ of a bounded function on an open subset $\Omega \subset E$ (coinciding on $\mathbb{R}^n$ with the supremum over all `AffineMap` minorants), its coincidence with the greatest convex minorant `Convex.convexEnvelopeOf` on open domains (both convex and non-convex) and `Convex.IsConvexEnvelopeOn` on convex open domains, and slice monotonicity along continuous linear maps.
- **Theorem 2.1**: Sharpness of the $o(\epsilon)$ convergence rate for $\Gamma$-regularization of compactly supported Lipschitz perturbations of smooth strictly convex functions on the unit disk $\Omega = B_0(1) \subset \mathbb{R}^2$, for every modulus $\phi : [0, \delta] \to \mathbb{R}$ ($\delta > 0$) with $\phi(0) = 0$, $\phi(t) > 0$ on $(0, \delta]$, and $\phi(t) \to 0$ as $t \searrow 0$ (without requiring any additional monotonicity assumption on $\phi$). Both the quantitative lower bound ($\ge 1/2$ for all sufficiently small $t > 0$) and the `EReal`-valued `Filter.liminf` statement (`> 0`) are proved, together with a non-degeneracy witness on $\phi(t) = t^2$ and positive domain measure (`volume_unitBall_pos`).

Section 1 also quotes Theorem 1.1 as an informal historical summary of Lachand-Robert and Peletier (2001) introduced with unnamed *"further technical assumptions on the function $f$"*; since those auxiliary hypotheses are unstated in the preprint and Theorem 1.1 is neither proved nor used in Section 2, it is treated as background context rather than formalized here.

## Modules and Main Declarations

All declarations live inside `namespace Papers.arxiv_2410_19805`, exported through [Papers/arxiv_2410_19805.lean](Papers/arxiv_2410_19805/):

- [GammaRegularization.lean](Papers/arxiv_2410_19805/GammaRegularization.lean): `IsAffineMinorantOn`, `gammaRegularization`, `bddBelow_image_of_isBounded`, `gammaRegularization_eq_sSup_affineMap`, `gammaRegularization_eq_convexEnvelopeOf_of_mem_interior`, `gammaRegularization_eq_convexEnvelopeOf_of_mem_open`, `gammaRegularization_convexOn_interior`, `le_gammaRegularization_of_isConvexMinorantOf`, `isConvexEnvelopeOn_gammaRegularization`, `gammaRegularization_comp_linearMap_le`.
- [SmoothModulus.lean](Papers/arxiv_2410_19805/SmoothModulus.lean): `smoothModulus`, `modulusInv`, `contDiff_tsum_of_uniform_iteratedDeriv`, `iteratedDeriv_tsum_of_uniform_iteratedDeriv`, `smoothEvenWeight`, `contDiff_smoothEvenWeight`, `iteratedDeriv_smoothEvenWeight_zero`, `smoothEvenWeight_pos_of_ne_zero`, `smoothEvenWeight_le_three_mul`.
- [RadialConvexFunction.lean](Papers/arxiv_2410_19805/RadialConvexFunction.lean): `antiderivOnce`, `doubleAntideriv`, `contDiff_doubleAntideriv`, `doubleAntideriv_neg`, `strictConvexOn_doubleAntideriv`, `doubleAntideriv_le_of_le_three_mul`, `contDiff_comp_norm_of_flat`, `strictConvexOn_comp_norm`.
- [PerturbationConstruction.lean](Papers/arxiv_2410_19805/PerturbationConstruction.lean): `tentFun1D`, `perturb1D`, `gammaRegularization_perturb1D_zero_le`, `perturb1D_sub_gammaRegularization_div_ge`, `Vec2`, `tentFun2D`, `lipschitzWith_tentFun2D`, `hasCompactSupport_tentFun2D`, `tsupport_tentFun2D_subset_ball`, `convexLocus`, `isOpen_convexLocus`, `convexLocus_subset`, `convexLocus_eq_sUnion_locallyConvex`, `volume_ball_diff_convexLocus_tentFun2D`.
- [MainTheorem.lean](Papers/arxiv_2410_19805/MainTheorem.lean): `exists_smooth_strictConvex_perturbation_eventually_ge`, `exists_smooth_strictConvex_perturbation_gap`, `exists_smooth_strictConvex_perturbation_gap_sq`, `volume_unitBall_pos`.
