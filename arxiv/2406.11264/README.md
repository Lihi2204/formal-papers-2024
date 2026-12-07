# Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control (`arXiv:2406.11264`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yongchun Bi, Jun Zheng, and Guchuan Zhu, *"Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control"* (`arXiv:2406.11264`, 2024-06-17, `ISS_Dirichlet_arxiv_0617.tex`).

All declarations live in `namespace Papers.arxiv_2406_11264` and are proved cleanly with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms.

## Source & Attribution

- **Title**: *Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control*
- **Author(s)**: Yongchun Bi, Jun Zheng, Guchuan Zhu
- **Copyright**: Copyright © 2024 Yongchun Bi, Jun Zheng, Guchuan Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.11264 (`arXiv:2406.11264v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

The formalization covers all 11 mathematical statements in §§2–5 of the compiled source (`6` Lemmas, `2` Propositions, `3` Theorems), together with the underlying time-invariant backstepping kernels, Volterra transform calculus, Robin–Dirichlet parabolic maximum principle, observer gain Volterra equation, and non-vacuity witnesses:

- **Shared mathematical foundations**: builds on `PaperLib.Analysis.Calculus.PlanarPartial` (`partialFst`, `partialSnd`), `PaperLib.Analysis.PDE.NonlinearGoursat.Basic`, `TauCeti.Analysis.Calculus.ParametricIntegral`, `PaperLib.Analysis.IntegralEquation.Volterra.{Defs,Bounds,Resolvent}`, `TauCeti.Analysis.SpecialFunctions.{RegularizedHypergeometric,BesselI}`, `PaperLib.Analysis.SpecialFunctions.Bessel`, `PaperLib.Analysis.RadonTransform.BesselZero`, `PaperLib.Analysis.ODE.ControlBarrier` (`ODE.IsClassK`, `ODE.IsClassKL`), and `Mathlib.MeasureTheory.Function.LpSeminorm.Defs` (`MeasureTheory.eLpNorm`).
- **Scope note on non-theorem sections**: Section 6 (`Numerical Results`) presents illustrative numerical simulation plots (`\label{fig1}`–`\label{fig5}`, referencing 17 external `.eps` assets under `\graphicspath{{eps/}}` omitted from the staged LaTeX snapshot) without formal mathematical theorem statements, and Section 7 (`Conclusion`) is prose discussion; neither section introduces additional mathematical claims.

## Paper-to-Lean Correspondence

| Source item (`ISS_Dirichlet_arxiv_0617.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Lemma 3.1 (`\label{proposition kernel}`, L236) | `kernelK`, `kernelK_isKernelKTypeSolOn`, `kernelK_eq_bessel`, `lemma_3_1_kernelK_unique` | `KernelFeedback`, `KernelUniqueness` |
| Lemma 3.2 (`\label{lem.1'}`, L270) | `kernelL`, `kernelL_isKernelKTypeSolOn`, `lemma_3_2_plant_to_target`, `lemma_3_2_target_to_plant`, `lemma_3_2_plant_equiv_target` | `KernelFeedback`, `KernelUniqueness`, `BacksteppingEquiv` |
| Proposition 3.3 (`\label{ISS-target}`, L316) | `targetISSConst`, `proposition_3_3_target_iss` | `ParabolicMaxPrinciple` |
| Theorem 3.4 (`\label{original main result}`, L328) | `stateFeedbackISSConst`, `theorem_3_4_state_feedback_iss`, `theorem_3_4_state_feedback_iss_classKL` | `BacksteppingEquiv` |
| Lemma 4.1 (`\label{kernel proposition}`, L710) | `kernelM`, `kernelM_isKernelMTypeSolOn`, `kernelM_eq_besselJ`, `kernelMaxNorm_kernelM`, `lemma_4_1_kernelM_unique` | `KernelObserver`, `KernelUniqueness` |
| Lemma 4.2 (`\label{kernelpx proposition}`, L749) | `IsObserverGainSol`, `observerGainP`, `lemma_4_2_observerGainP` | `ObserverGain` |
| Lemma 4.3 (`\label{lem.2'}`, L803) | `kernelN`, `kernelN_isKernelMTypeSolOn`, `lemma_4_3_error_to_target`, `lemma_4_3_target_to_error`, `lemma_4_3_error_equiv_target` | `KernelObserver`, `KernelUniqueness`, `BacksteppingEquiv` |
| Theorem 4.4 (`\label{error main result}`, L882) | `errorISSConst`, `theorem_4_4_error_iss`, `abs_error_zero_le_of_isErrorSol`, `theorem_4_4_error_iss_classKL` | `BacksteppingEquiv` |
| Lemma 5.1 (`\label{observer inverse transfer}`, L924) | `lemma_5_1_observer_to_target`, `lemma_5_1_target_to_observer`, `lemma_5_1_observer_equiv_target` | `BacksteppingEquiv` |
| Proposition 5.2 (`\label{ISS-observer-target}`, L935) | `observerTargetISSConst`, `proposition_5_2_observer_target_iss`, `proposition_5_2_observer_target_iss_classKL` | `OutputFeedbackISS` |
| Theorem 5.3 (`\label{ISS-output-feedback-closedloop}`, L951) | `outputFeedbackISSConst`, `theorem_5_3_output_feedback_iss`, `theorem_5_3_output_feedback_iss_classKL`, `theorem_5_3_output_feedback_closedloop_plant_observer` | `OutputFeedbackISS` |

## Module Structure

- `Papers/arxiv_2406_11264.lean`: top-level module importing all submodules.
- `Papers/arxiv_2406_11264/Domains.lean`: spatial-temporal and triangular domains (`kernelTriangle`, `qtOpen`, `qtClosed`), `L^∞` norms via `eLpNorm`, `IsAdmissibleLambda`, `cUnder`, `IsC21On`, kernel PDE predicates, and Volterra transforms.
- `Papers/arxiv_2406_11264/SpecialFns.lean`: analytic regularized hypergeometric building blocks `regHypE` and `sinhcDiv` and bridges to Bessel `I_0`, `I_1`, and `J_1`.
- `Papers/arxiv_2406_11264/CharCalculus.lean`: planar partial derivative regularity, parametric integral smoothness, within-triangle derivative identification, and d'Alembert characteristic wave operators.
- `Papers/arxiv_2406_11264/KernelFeedback.lean`: closed-form feedback kernels `kernelK` and `kernelL`, PDE verification, and modified Bessel representation `(6)`.
- `Papers/arxiv_2406_11264/KernelObserver.lean`: closed-form observer kernels `kernelM` and `kernelN`, PDE verification, Bessel `J₁` formula (Lemma 4.1), and uniform sharp norm `‖m‖_∞ = c₀ / 2`.
- `Papers/arxiv_2406_11264/KernelUniqueness.lean`: uniqueness on `kernelTriangle` for `(5)`, `(10)`, `(22)`, and `(31)` (Lemmas 3.1, 3.2, 4.1, and 4.3).
- `Papers/arxiv_2406_11264/SystemsDefs.lean`: PDE solution predicates (`IsRobinDirichletTargetSol`, `IsPlantSol`, `IsPlantTargetSol`, `IsObserverSol`, `IsErrorSol`, `IsErrorTargetSol`, `IsObserverTargetSol`), feedback laws, compatibility conditions, and `L^∞` forcing estimates.
- `Papers/arxiv_2406_11264/ParabolicMaxPrinciple.lean`: exponential-weighted Robin–Dirichlet parabolic `L^∞` maximum principle and Proposition 3.3.
- `Papers/arxiv_2406_11264/ObserverGain.lean`: admissibility of `p₀`, existence, uniqueness, and `C¹` regularity of the observer gain `observerGainP` via Volterra Neumann series (Lemma 4.2).
- `Papers/arxiv_2406_11264/KernelResolvent.lean`: triangular integral swap, kernel resolvent identities for `(k, l)` and `(m, n)`, and two-sided Volterra invertibility.
- `Papers/arxiv_2406_11264/VolterraCalculus.lean`: joint space-time continuity and `C^{2,1}` parabolic PDE transformation calculus for signed Volterra operators.
- `Papers/arxiv_2406_11264/BacksteppingEquiv.lean`: backstepping equivalences (Lemmas 3.2, 4.3, 5.1), state-feedback closed-loop ISS (Theorem 3.4), and estimation error ISS (Theorem 4.4).
- `Papers/arxiv_2406_11264/OutputFeedbackISS.lean`: observer target ISS (Proposition 5.2) and output-feedback closed-loop ISS (Theorem 5.3).
- `Papers/arxiv_2406_11264/Witnesses.lean`: joint non-vacuity witness `witness_joint_nonvacuity` on a non-constant time-varying `λ(t)` with nonzero plant, observer, error, and disturbances.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2406_11264'
lake exe axioms --module 'Papers.arxiv_2406_11264'
```

## Formalization Notes

Source paper: Yongchun Bi, Jun Zheng, and Guchuan Zhu, *"Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control"* ([arXiv:2406.11264](https://arxiv.org/abs/2406.11264), `ISS_Dirichlet_arxiv_0617.tex`).
