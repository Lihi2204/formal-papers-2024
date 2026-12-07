# Decision-Focused Forecasting: A Differentiable Multistage Optimisation Architecture

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Egon Peršak and Miguel F. Anjos, *Decision-Focused Forecasting: A
Differentiable Multistage Optimisation Architecture* (`arXiv:2405.14719`).

## Formalization Notes

All mathematical definitions, recurrences, gradient decompositions, and quadratic programming formulations in `main.tex` (`arXiv:2405.14719`) are mathematically sound. Minor typographical notation variations in the source equations (such as $w$ vs. $\omega$ in Algorithm 1, $x_t$ vs. $z_t$ in Equation (6), global vs. local horizon indexing $\mathbf{s}_{t+h-1}$ vs. $\mathbf{s}_{h-1}$ in Equation (9), and $z_i^{\mathrm{in}/\mathrm{out}}$ vs. $\mathbf{x}_i^{\mathrm{in}/\mathrm{out}}$ in the box constraints of Equation (9)) are handled with consistent explicit indexing in the Lean 4 formalization.

## Source & Attribution

- **Title**: *Decision-Focused Forecasting: A Differentiable Multistage Optimisation Architecture*
- **Author(s)**: Egon Peršak, Miguel F. Anjos
- **Copyright**: Copyright © 2025 Egon Peršak, Miguel F. Anjos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.14719 (`arXiv:2405.14719v2`, 28 May 2025); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All formalized theorems and proofs are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Multistage Contextual Optimization Setting (Section 2, Equation (1))**:
   - Coordinate state readout projections `stateCoordProj` and `stateEuclideanProj` extracting state
     subvectors $s_t \subseteq x_t$ with operator-norm bound $\le 1$.
   - Sequential $H$-stage trajectory feasibility `IsFeasibleMultistageTraj`, recursive stage
     splitting, convexity of the multistage feasible trajectory set `convex_multistageFeasibleSet`,
     relatively complete recourse `HasRelativelyCompleteRecourseOn` with inductive trajectory
     existence, and risk-neutral Bochner-integrated expected objective `expectedMultistageObj`.
2. **Decision-Focused Regret & Recurrent DFF Rollout (Section 2 Equation (2), Section 3, Algorithm 1)**:
   - Decision regret loss `decisionRegret`, non-negativity, global optimality at exact forecasts, and
     Fréchet-derivative equivalence between regret and raw downstream objective.
   - Sliding-window subtask partitioning `subtaskStartFinset` with exact count $H - h - l + 1$
     (specializing to $41{,}953$ subtasks for $H = 42{,}048$, $h = l = 48$).
   - Recurrent DFF state and decision rollouts `dffStateSeq` and `dffDecisionSeq`, strict forecast
     causality, invariant-domain feasibility preservation, additive subtask loss `dffSubtaskLoss`,
     backward-index reversal (`dffBackwardSum_eq_dffSubtaskLoss`), minibatch empirical loss
     `dffBatchLoss`, and gradient-descent parameter updates `dffWeightStep`.
3. **Gradient Analysis, State-Path Adjustment & Intertemporal Sensitivity (Section 3.1, Equations (3)–(8))**:
   - Stage-0 and recursive stage-$i$ Fréchet chain rules for decisions and stage costs, inductive
     rollout differentiability, and unrolled state-path sensitivity adjustment
     `dffStatePathAdjustment` via discrete sensitivity propagators `Dynamics.rolloutPropagator`.
   - Exact decomposition of DFF minus conventional myopic DFL (`dff_sub_dfl_decisionSensitivity_eq_statePathAdjustment`),
     coincidence when intertemporal state Jacobians vanish, and a concrete two-stage quadratic
     tracking witness (`dfl_vs_dff_sign_reversal_witness`) where myopic DFL has strictly opposite
     gradient sign to DFF.
   - Vanishing partial intertemporal Fréchet derivative with respect to state coordinates entering
     only strictly slack inequality constraints along the perturbation slice (allowing active
     constraints on complementary state coordinates; `hasFDerivAt_intertemporal_inactive_zero`),
     paired with active-vs-inactive and mixed 2D witnesses
     (`intertemporal_inactive_active_mismatch_witness`,
     `intertemporal_mixed_active_inactive_witness`).
4. **Battery Storage Arbitrage & Portfolio Optimisation Formulations (Sections 4.1–4.2, Equations (9)–(10))**:
   - **Battery storage arbitrage (Section 4.1, Equation (9))**: parameter specification (`h = 48`,
     `λ = 0.1`, `ε = 0.05`, `γ = 0.9`, `c^{in} = 0.5`, `c^{out} = 0.2`, `B = 1`), relatively
     complete recourse on $[0, B]$, compactness and convexity of the trajectory feasible set, strict
     convexity via positive-definite Hessian bridge, existence and uniqueness of `batteryOptSol`,
     and closed-form $h = 1$ interior sensitivity with non-zero intertemporal state derivative.
   - **Multistage portfolio optimisation (Section 4.2, Equation (10))**: parameter specification
     (`n = 5`, `h = 7`, `l = 21`, `γ = 1 / 2`, `Λ = 0.2`), equally weighted portfolio `ewpWeights`,
     no-shorting/no-leverage simplex, Euclidean turnover constraint $\|\Delta_i\|_2 \le \Lambda$,
     existence and uniqueness of `portfolioOptSol`, decoupled non-intertemporality without turnover
     bounds, transient zero intertemporal gradient under strict turnover slackness, and an explicit
     two-asset boundary witness (`portfolio_active_turnover_intertemporal_witness`) with non-zero
     intertemporal Fréchet derivative when the turnover bound is active.
   - *Scope note*: Empirical neural-network training runs and test-loss curves reported on external
     electricity-price and equity-index datasets in Sections 4.1–4.2 are empirical experiments rather
     than mathematical theorem statements; all mathematical formulations, optimization properties, and
     analytical sensitivity regimes are formalized.

## Section-to-Module Map

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2 (`Setting`, Equation (1)) | [`MultistageSetting.lean`](Papers/arxiv_2405_14719/MultistageSetting.lean) | `stateCoordProj`, `stateEuclideanProj`, `IsFeasibleMultistageTraj`, `convex_multistageFeasibleSet`, `HasRelativelyCompleteRecourseOn`, `exists_feasibleMultistageTraj_of_recourse`, `expectedMultistageObj` |
| Section 2 (Equation (2)) & Section 3 (Figure 1, Algorithm 1) | [`DffArchitecture.lean`](Papers/arxiv_2405_14719/DffArchitecture.lean) | `decisionRegret`, `hasFDerivAt_decisionRegret_iff`, `subtaskStartFinset`, `card_subtaskStartFinset`, `dffStateSeq`, `dffDecisionSeq`, `dffSubtaskLoss`, `dffBackwardSum_eq_dffSubtaskLoss`, `dffBatchLoss`, `dffWeightStep` |
| Section 3.1 (`Analysis of Gradients`, Equations (3)–(8)) | [`GradientAnalysis.lean`](Papers/arxiv_2405_14719/GradientAnalysis.lean) | `hasFDerivAt_dffDecisionSeq_zero`, `hasFDerivAt_dffDecisionSeq_step`, `dffStatePathAdjustment`, `fderiv_dffDecisionSeq_eq_direct_add_statePath`, `dfl_vs_dff_sign_reversal_witness`, `hasFDerivAt_intertemporal_inactive_zero`, `intertemporal_inactive_active_mismatch_witness`, `intertemporal_mixed_active_inactive_witness` |
| Section 4.1 (`Battery Storage`, Equation (9)) | [`BatteryStorage.lean`](Papers/arxiv_2405_14719/BatteryStorage.lean) | `BatteryStorageParams`, `batteryDefaultParams`, `batteryFeasibleSet`, `hasRelativelyCompleteRecourseOn_battery`, `batteryPlanningObj`, `strictConvexOn_batteryPlanningObj`, `existsUnique_batteryPlanningOpt`, `batteryOptSol`, `fderiv_battery_h1_interior_state_ne_zero` |
| Section 4.2 (`Portfolio Optimisation`, Equation (10)) | [`PortfolioOptimisation.lean`](Papers/arxiv_2405_14719/PortfolioOptimisation.lean) | `PortfolioParams`, `portfolioDefaultParams`, `ewpWeights`, `portfolioFeasibleSet`, `portfolioPlanningObj`, `existsUnique_portfolioPlanningOpt`, `portfolioDecoupledOptSol_independent_of_sInit`, `fderiv_portfolioOptSol_state_eq_zero_of_strictlySlack`, `portfolio_active_turnover_intertemporal_witness` |
| Reusable parametric NLP & rollout sensitivity foundations | [`InactiveConstraint.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/NonlinearProgramming/InactiveConstraint.lean), [`RolloutSensitivity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Control/RolloutSensitivity.lean) | `Optimization.paramIneqFeasibleSet`, `Optimization.IsStrictlySlackAt`, `Optimization.hasFDerivAt_zero_of_strictConvexOn_isStrictlySlackAt`, `Dynamics.paramStateRollout`, `Dynamics.rolloutPropagator`, `Dynamics.statePathAdjustment`, `Dynamics.hasFDerivAt_paramStageDecision_step` |
