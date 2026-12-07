# Ruderman & Efimov (2025): Non-Overshooting Continuous Sliding Mode Control

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from Michael Ruderman and Denis Efimov,
*"Non-overshooting continuous in convergence sliding mode control of second-order systems"*
(`arXiv:2406.14000v3`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

1. **Remark 6 (Section 3.3, `LAST_version_for_Arxiv.tex` lines 625–631, `arXiv:2406.14000v3`): Quadrant index of the invariant cone**
   - **Note**: Line 630 states that the closed-loop system (Eq. (3)) *"admits an invariant cone in the second and third quadrants"* (`"in the second and third quadrants"`). However, lines 550–551 explicitly prove that trajectories enter the **second or fourth quadrants** ($\zeta(t) = x_2(t)/x_1(t) < 0$), matching both Figure 1 and the invariant set $\{x \in \mathbb{X} : x_1 x_2 < 0,\; \theta \le z(x) \le 2(D+\gamma)\} \cup \{0\}$. In the third quadrant ($x_1 < 0, x_2 < 0$), trajectories have $\dot x_1 = x_2 < 0$ and $\dot x_2 = \gamma + x_2^2/|x_1| + d(t) \ge \gamma - D > 0$, so $x_2$ increases strictly until crossing into the second quadrant ($x_1 < 0, x_2 > 0$).
   - **Lean counterexample**: `Papers.arxiv_2406_14000.third_quadrant_cone_counterexample` in [`FiniteTimeControl.lean`](Papers/arxiv_2406_14000/FiniteTimeControl.lean) constructs the concrete third-quadrant initial state $x_0 = (-1, -2)$ for $D = 1$, $\gamma = 3$ (satisfying Eq. (5), $\gamma > D^{3/2} + D + \frac{1}{2}$: $1^{3/2} + 1 + 1/2 = 2.5 < 3$), $d \equiv 0$, and $\theta = 2 \in (0, 2(\gamma - D)]$ with $z(x_0) = 4 \in [\theta, 2(D + \gamma)] = [2, 8]$, and proves that the closed-loop solution reaches a time $t > 0$ with $x(t) \neq 0$, $x_1(t) < 0$, $x_2(t) = 0$, and $z(x(t)) = 0 < \theta$, exiting both the third quadrant and the $z \ge \theta$ cone before reaching the origin.
   - **Formalized statement**: `Papers.arxiv_2406_14000.invariantConeQ2Q4_forwardInvariant` and `Papers.arxiv_2406_14000.invariantConeQ2Q4_attractive` in [`FiniteTimeControl.lean`](Papers/arxiv_2406_14000/FiniteTimeControl.lean) formalize the repaired invariant cone `invariantConeQ2Q4 γ D θ` in the **second and fourth quadrants** ($\{x \in \mathbb{X} : x_1 x_2 < 0 \land \theta \le z(x) \le 2(D + \gamma)\} \cup \{0\}$), proving forward invariance for $0 \le D < \gamma$ and $\theta \le 2(\gamma - D)$ and both finite-time and pre-origin attractivity on $[t_2, T_{\mathrm{traj}}(x))$ for $0 < \theta < 2(\gamma - D)$ under Eq. (5) ($\gamma > D^{3/2} + D + \frac{1}{2}$).

## Source & Attribution

- **Title**: *Non-overshooting continuous in convergence sliding mode control of second-order systems*
- **Author(s)**: Michael Ruderman, Denis Efimov
- **Copyright**: Copyright © 2025 Michael Ruderman, Denis Efimov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14000 (`arXiv:2406.14000v3`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**:
  - **Section 2.1–2.2**: Perturbed second-order integrator on `EuclideanSpace ℝ (Fin 2)` with Lebesgue-measurable essentially bounded matched disturbances `‖d‖_∞ ≤ D`, admissible domain $\mathbb{X} = \{x_1 \neq 0\} \cup \{0\}$, discontinuous feedback control law (Eq. (2)) and Filippov convexification (Eq. (3)), and robust class-$\mathcal{K}$ finite-time stabilization goal (`closedLoop_problem_goal`).
  - **Appendix**: Time-scaled Carathéodory auxiliary system (Eq. (A.1)), global existence and uniqueness (`exists_auxSol`, `aux_wellPosed`), invariance of $\mathcal{X}$ and $\mathbb{X}$ (`auxSol_mem_axisZeroSet`, `auxSol_mem_stateDomain`), and Appendix Lemma 7 uniform global asymptotic stability with explicit class-$\mathcal{KL}$ decay under $\gamma > D^{3/2} + D + \frac{1}{2}$ (`aux_origin_ugas`).
  - **Section 3.1**: Bi-directional time-scaling correspondence (Eq. (4)) (`auxSol_to_closedLoopSol_on`, `closedLoopSol_to_auxSol_on`) and Proposition 1 establishing global existence, uniqueness, and forward invariance of $\mathbb{X}$ for the closed-loop system Eq. (3) (`closedLoop_prop1`).
  - **Section 3.2**: Strict Lyapunov function (Eq. (6), `lyapV`), differential inequality (Eq. (7)) via Young's inequality (`lyapV_cl_deriv_le`), Theorem 2 uniform boundedness and uniform global attractivity (`closedLoop_thm2_gas`), and Remark 3 non-overshooting and origin-only contact with $x_1 = 0$ (`closedLoop_no_overshoot`).
  - **Section 3.3**: Auxiliary ratio variables $\zeta = x_2 / x_1$ and $z = x_2^2 / |x_1|$, finite-time entry into the second and fourth quadrants (`closedLoop_enters_q2_or_q4`), lower separation $z(t) \ge \theta > 0$ (`closedLoop_ratioZ_lower_bound`), square-root Lyapunov decay $\dot V \le -\kappa\sqrt{V}$ (`lyapV_cl_deriv_le_neg_sqrt`, `lyapV_cl_deriv_le_neg_sqrt_of_ratioZ_ge`), Theorem 4 finite-time convergence (`closedLoop_thm4_ftc`), Proposition 5 uniform control amplitude bound (`closedLoop_prop5_control_bound`, `closedLoop_prop5_filippov_control_bound`), forward invariance and attractiveness of $\{z \le 2(D + \gamma)\}$ with steady-state bound $2D + 3\gamma$ (`ratioZ_sublevel_forwardInvariant`, `control_steadyState_bound`, `ratioZ_sublevel_attractive`), and repaired Remark 6 invariant cone (`invariantConeQ2Q4_forwardInvariant`, `invariantConeQ2Q4_attractive`).
  - **Section 3.4**: Thresholding (`thresholdControl`, Eq. (8)) and regularized (`regularizedControl`, Eq. (9)) numerical control laws and their exact off-axis / pointwise limit relations to Eq. (2).
- **Non-formalized empirical content**: Sections 2.3 (illustrative simulation plots), 3.4 (Euler simulation plots), and 4 (actuator hardware experiments and benchmark comparisons) report numerical and physical experiments rather than mathematical theorems.
- **Discrepancy noted**: Remark 6 (L630) refers to the "second and third quadrants" instead of the second and fourth quadrants; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | Content | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| §2.1–2.2, §3.1–3.4, App. | Domains $\mathcal{X}, \mathbb{X}$, bounded $d$, gain condition, controls (Eqs. (2), (8), (9)), systems (Eqs. (A.1), (3)), $\zeta, z, \phi$ | [`Defs.lean`](Papers/arxiv_2406_14000/Defs.lean) | `axisZeroSet`, `stateDomain`, `IsBoundedDisturbance`, `GainCond`, `controlLaw`, `controlSet`, `auxField`, `IsAuxSol`, `closedLoopField`, `IsClosedLoopSol`, `ratioZeta`, `ratioZ`, `scaledTime` |
| §3.2, App. | Lyapunov function (Eq. (6)), $\mathcal{K}_\infty$ bounds, Young's inequalities, Eq. (7) | [`Lyapunov.lean`](Papers/arxiv_2406_14000/Lyapunov.lean) | `lyapZ1`, `lyapV`, `isLyapunovPosDef_lyapV`, `isRadiallyUnbounded_lyapV`, `young_sqrt_sq`, `young_dist_mul`, `lyapV_aux_deriv_le`, `lyapV_cl_deriv_le` |
| App., §3.1 (1–2) | Auxiliary system (Eq. (A.1)) global well-posedness, invariance, Appendix Lemma 7 UGAS | [`AuxiliarySystem.lean`](Papers/arxiv_2406_14000/AuxiliarySystem.lean) | `axisAuxSol`, `exists_auxSol`, `auxSol_unique`, `aux_wellPosed`, `lyapV_aux_le_decay`, `aux_origin_ugas` |
| §3.1, §3.3 ($z$-bound) | $\zeta$/$z$ derivatives, $\mathbb{X}$-invariance, zero absorption, Proposition 1, time scaling (Eq. (4)) | [`ClosedLoopWellPosedness.lean`](Papers/arxiv_2406_14000/ClosedLoopWellPosedness.lean) | `hasDerivAt_ratioZeta_of_cl`, `hasDerivAt_ratioZ_of_cl`, `closedLoopSol_mem_stateDomain`, `closedLoopSol_ratioZ_le`, `closedLoop_prop1`, `auxSol_to_closedLoopSol_on`, `closedLoopSol_to_auxSol_on` |
| §3.2 | Global $\dot V \le -\kappa\sqrt{V}$, Theorem 2, Remark 3 non-overshooting | [`Stability.lean`](Papers/arxiv_2406_14000/Stability.lean) | `clDecayRate`, `sqrt_lyapV_cl_le`, `closedLoopSol_settles_by_lyapV`, `clBoundKInf`, `clUGASBound`, `closedLoop_thm2_gas`, `closedLoop_no_overshoot` |
| §2.1, §3.3 | Theorem 4, $\zeta$/$z$ separation, Prop. 5 & $2D + 3\gamma$ bounds, Remark 6 cone & counterexample | [`FiniteTimeControl.lean`](Papers/arxiv_2406_14000/FiniteTimeControl.lean) | `closedLoop_enters_q2_or_q4`, `closedLoop_ratioZ_lower_bound`, `closedLoop_thm4_ftc`, `closedLoop_problem_goal`, `closedLoop_prop5_control_bound`, `control_steadyState_bound`, `invariantConeQ2Q4_forwardInvariant`, `third_quadrant_cone_counterexample`, `intended_domain_nonvacuity_witness` |
| Umbrella | Re-exports all modules of the formalization | [`../arxiv-2406.14000.lean`](Papers/arxiv_2406_14000/) | Exports all declarations under `Papers.arxiv_2406_14000` |
