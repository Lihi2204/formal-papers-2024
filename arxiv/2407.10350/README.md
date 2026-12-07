# `arXiv:2407.10350`: A proximal-gradient inertial algorithm with Tikhonov regularization: strong convergence to the minimal norm solution

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Szilárd Csaba László's preprint `arXiv:2407.10350` (`proxgradtikhonovnew1.tex`, submitted 2024-07-14) in Lean 4 under standard Lean axioms.

## Formalization Notes

Source verified: Szilárd Csaba László, *A proximal-gradient inertial algorithm with Tikhonov regularization: strong convergence to the minimal norm solution*, `arXiv:2407.10350` (`proxgradtikhonovnew1.tex`, submitted 2024-07-14).

None.

## Source & Attribution

- **Title**: *A proximal-gradient inertial algorithm with Tikhonov regularization: strong convergence to the minimal norm solution*
- **Author(s)**: Szilárd Csaba László
- **Copyright**: Copyright © 2024 Szilárd Csaba László (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10350 (`arXiv:2407.10350v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems, and analytical model properties in `proxgradtikhonovnew1.tex` (`arXiv:2407.10350`), proved unconditionally in arbitrary real Hilbert spaces under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Composite convex optimization problem `(P)` (`IsCompositeConvexProblem`, `argminComposite`), existence and uniqueness of the minimal-norm minimizer (`minNormMinimizer`), Nesterov-style weight condition `(T)` (`IsConditionT`, `alphaSeq`), and algorithm `(TIREPROG)` together with its polynomial specialization `(TIREPROG-p)` and `(TIREPROG-spec)` (`Defs.lean`).
- Appendix A descent and modified Beck–Teboulle proximal-gradient inequalities, Tikhonov-regularized smooth/composite objectives, Appendix B pillar lemmas, and the Lyapunov energy inequality (`DescentAndPillars.lean`).
- Appendix C Tikhonov-regularized minimizer properties (`tikhonovMinimizer`), quadratic growth, consecutive-step stability, strong convergence to the minimal-norm minimizer in general real Hilbert spaces via weak compactness, and composite energy upper bounds (`TikhonovProperties.lean`).
- Main convergence theorems for general weights and Tikhonov schedules (`strong_convergence_and_rates` / , `fast_energy_rates` / ) (`Convergence.lean`).
- Polynomial weight and Tikhonov schedule specializations (`polynomial_strong_convergence_and_rates` / , `polynomial_fast_energy_rates` / , `model_convergence_polynomial_schedule` / ) and analytical verification of Section 4 Experiment 1 and Experiment 2 models—including convexity, Lipschitz gradient constants, minimizer characterizations, closed-form proximal maps, and an intended-domain strong-convergence instantiation (`PolynomialSchedule.lean`).

Figures (`comp1.eps`, `comp2.eps`, `bottikh.eps`, `withoutfirsttikh.eps`, `withoutsecontikh.eps`, `withouttikh.eps`) are numerical trajectory plots from experimental runs and are not part of the analytical proof statements.

## Module Map

All declarations live strictly inside `namespace Papers.arxiv_2407_10350`:

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2407_10350/Defs.lean`](Papers/arxiv_2407_10350/Defs.lean) | Section 1 | `IsCompositeConvexProblem`, `minNormMinimizer`, `IsConditionT`, `alphaSeq`, `IsTireprogSeq`, `tireprogX`, `polyWeight`, `polyTikhonov`, `isConditionT_polyWeight` |
| [`Papers/arxiv_2407_10350/DescentAndPillars.lean`](Papers/arxiv_2407_10350/DescentAndPillars.lean) | Appendix A, Section 2 setup (, `\eqref{energy}`), Appendix B | `descent_lemma`, `grad_coercivity_bregman`, `modified_beck_teboulle_f6`, `tikhonov_beck_teboulle_tf4`, `pillar_left_side_bound`, `etaSeq`, `energyFunctional_succ_sub_le` |
| [`Papers/arxiv_2407_10350/TikhonovProperties.lean`](Papers/arxiv_2407_10350/TikhonovProperties.lean) | Appendix C (`\eqref{fontos0}`, `\eqref{lfos}`, `\eqref{fontos2}`, `\eqref{fontos3}`, `\eqref{fontos5}`) | `tikhonovMinimizer`, `norm_tikhonovMinimizer_succ_sub_le`, `tendsto_tikhonovMinimizer_minNormMinimizer`, `compositeObj_sub_minNormMinimizer_le` |
| [`Papers/arxiv_2407_10350/Convergence.lean`](Papers/arxiv_2407_10350/Convergence.lean) | Section 2 | `piSeq`, `energyFunctional_le_telescoping`, `strong_convergence_and_rates`, `fast_energy_rates` |
| [`Papers/arxiv_2407_10350/PolynomialSchedule.lean`](Papers/arxiv_2407_10350/PolynomialSchedule.lean) | Section 3, Section 1.2, Section 4 | `polynomial_strong_convergence_and_rates`, `polynomial_fast_energy_rates`, `model_convergence_polynomial_schedule`, `exp1_isCompositeConvexProblem`, `exp1_proximalMap_eq`, `exp2_argminComposite_eq`, `exp2_proximalMap_eq`, `exp2_tireprog_strong_convergence` |
| [`Papers/arxiv_2407_10350.lean`](Papers/arxiv_2407_10350/) | Root export | Re-exports all five submodules |
