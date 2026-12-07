# Distributed Model-Predictive Energy Management Strategy for Shipboard Power Systems Considering Battery Degradation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Satish Vedula, Seyyed Shaho Alaviani, and Olugbenga Moses Anubi, *"Distributed Model-Predictive Energy Management Strategy for Shipboard Power Systems Considering Battery Degradation"* (`arXiv:2407.14917v2`, `main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

The following two minor notational discrepancies appear in the compiled LaTeX source `main.tex` (`arXiv:2407.14917v2`) and are resolved in the formalization:

1. **Remaining Capacity Percentage vs. Capacity Loss Percentage (Section 3, "Model Development", line 115)**
   - **Source statement (`arXiv:2407.14917v2`, `main.tex`, line 115)**: Following Eq. (4) for battery capacity loss $Q_L(t)$ in ampere-hours, the text writes
     $$\Delta Q\% = \frac{Q - Q_L(t)}{Q} \times 100$$
     while describing $\Delta Q\%$ in prose as "capacity loss (%)".
   - **Note**: For a battery with positive nominal capacity $Q > 0$ and capacity loss $0 < Q_L(t) < Q$, the expression $\frac{Q - Q_L(t)}{Q} \times 100$ equals $100$ at $Q_L(t) = 0$ and decreases strictly as $Q_L(t)$ grows; thus it measures the **remaining capacity percentage**, whereas the relative **capacity loss percentage** (which starts at $0\%$ when $Q_L(t) = 0$, increases strictly with $Q_L(t)$, and is plotted in Section 5, Fig. 6) is its complement $\frac{Q_L(t)}{Q} \times 100$.
   - **Compiling counterexample**: For $Q = 100\,\mathrm{Ah}$ and $Q_L = 10\,\mathrm{Ah}$, `remainingCapacityPct 100 10 = 90` whereas `capacityLossPct 100 10 = 10` (`remainingCapacityPct_ne_capacityLossPct_example` in `Papers/arxiv_2407_14917/WeightTradeoff.lean`).
   - **Formalized statement**: Both `remainingCapacityPct` and `capacityLossPct` are defined in `Papers/arxiv_2407_14917/PowerSystemModel.lean`, satisfying the exact partition identity `remainingCapacityPct_add_capacityLossPct` ($\text{remaining}\% + \text{loss}\% = 100$ for $Q \ne 0$), strict monotonicity `capacityLossPct_strictMono` for $Q > 0$, and the zero-order-hold capacity-loss percentage bound `capacityLossPct_zohBatteryCurrent_le_l2_bound` in `Papers/arxiv_2407_14917/WeightTradeoff.lean`.

2. **Battery Subproblem Variable Index in Dual Decomposition (Section 4.1, Eq. (10b), line 166)**
   - **Source statement (`arXiv:2407.14917v2`, `main.tex`, line 166)**: For the $j$-th battery/PCM node ($j \in \{1, \dots, n_b\}$), Eq. (10b) writes
     $$\mathbf{p}^*_{b_j}(\boldsymbol{\lambda}) = \operatorname*{arg\,min}_{\mathbf{p}_{b_j} \in \mathcal{X}_b} \left\{ C_{b_j}(\mathbf{p}_{b_j}) + \boldsymbol{\lambda}^\top \mathbf{p}_{b_i} \right\},$$
     using subscript $i$ rather than $j$ on the linear dual coupling term $\boldsymbol{\lambda}^\top \mathbf{p}_{b_i}$.
   - **Note**: In a multi-battery system ($n_b \ge 2$), the $j$-th battery subproblem minimizes over $\mathbf{p}_{b_j}$, so its Lagrange multiplier coupling term must be $\boldsymbol{\lambda}^\top \mathbf{p}_{b_j}$ (as subsequently written in Eq. (12b), line 181, and Eq. (14), line 211) in order for the global Lagrangian Eq. (9) to separate across nodes.
   - **Compiling counterexample**: For $n_b = 2$ and $h = 5$ with multiplier $\boldsymbol{\lambda} = \mathbf{1}$ and distinct battery profiles $\mathbf{p}_{b,0} = \mathbf{0}$ and $\mathbf{p}_{b,1} = \mathbf{1}$, `inner ℝ (oneVec 5) (pB 0) = 0 ≠ 5 = inner ℝ (oneVec 5) (pB 1)` (`battery_dual_coupling_index_counterexample` in `Papers/arxiv_2407_14917/WeightTradeoff.lean`).
   - **Formalized statement**: `pcmLocalDualFun` and `pcmNodeMinimizer` in `Papers/arxiv_2407_14917/CentralizedMPC.lean` pair $\boldsymbol{\lambda}$ with the $j$-th battery variable $\mathbf{p}_{b_j}$, yielding exact nodewise Lagrangian and dual separability (`mpcLagrangian_eq_separable`, `mpcExtendedLagrangian_eq_separable`, and `mpcDualFun_eq_sum_localDualFun_sub`).

## Source & Attribution

- **Title**: *Distributed Model-Predictive Energy Management Strategy for Shipboard Power Systems Considering Battery Degradation*
- **Author(s)**: Satish Vedula, Seyyed Shaho Alaviani, Olugbenga Moses Anubi
- **Copyright**: Copyright © 2024 Satish Vedula, Seyyed Shaho Alaviani, Olugbenga Moses Anubi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.14917 (`arXiv:2407.14917v2`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

All mathematical definitions, circuit and dynamical models, optimization formulations, Lagrangian duality results, distributed dual ascent convergence proofs, and power-sharing trade-off properties in Sections 2–6 of `arXiv:2407.14917v2` (`main.tex`) are formalized on canonical Euclidean, measure-theoretic, and convex-polyhedral spaces inside `namespace Papers.arxiv_2407_14917`:

- **Section 2 (Notations) & Section 3 (Model Development, Eqs. 1–6)**: Horizon vectors and $\ell^1$/$\ell^2$ norm inequalities, polyhedral constraint sets, $\mathcal{L}_\infty[0,\infty)$ and $\mathcal{L}_2[0,\infty)$ signal spaces, continuous-time $RL$ generator (PGM) dynamics with constructive proportional-feedforward tracking control, battery/PCM series circuit algebra and continuous/discrete state-of-charge (SoC) dynamics with exact zero-order-hold (ZOH) discretization, Arrhenius ampere-hour capacity loss and its Cauchy–Schwarz $\mathcal{L}_2$ heuristic upper bound, static resistive load circuit, and unified DC-bus Kirchhoff power and current conservation.
- **Section 4 (Proposed Energy Management Method, Eqs. 7–14)**: Centralized MPC objective and feasible set, real and extended-real Lagrangian nodewise separability, concave dual function and distributed supergradients, rolled-out discrete SoC trajectories, polyhedral PGM and PCM inclusion sets, existence and uniqueness of the centralized quadratic MPC optimizer, closed-form Hilbert metric projection nodal subproblem solvers, exact gradient and global Lipschitz smoothness ($L_d = \sum_i \beta_i^{-1} + \sum_j \gamma_j^{-1}$) of the quadratic dual function, polyhedral Karush–Kuhn–Tucker (KKT) strong duality and saddle-point primal recovery, Fejér monotonicity and global primal/residual convergence of sequential distributed dual ascent for $0 < \alpha < 2 / L_d$, and a concrete five-step ($h = 5$) shipboard microgrid witness.
- **Section 5 (Numerical Simulation) & Section 6 (Conclusion)**: Single-PGM / single-PCM discrete energy conservation, two-weight $(\beta, \gamma)$ comparative statics (monotone reduction of battery usage and capacity-loss upper bound as $\gamma$ increases; opposite monotone response of generator tracking deviation and delivered energy as $\beta$ and $\gamma$ vary), ZOH continuous-time bridge to battery current $\mathcal{L}_2$ energy and Arrhenius capacity loss percentage, closed-form interior optimal power split, and a concrete five-step ($h = 5$) pulsed-power-load active-ramp trade-off witness. (Because the preprint's MATLAB/Simulink numerical curves were generated using proprietary Office of Naval Research ESRDC hardware tables not reproduced numerically in `main.tex`, the numerical experiments are formalized via these exact analytical trade-off theorems and explicit $h = 5$ pulsed-load benchmarks.)

## Module Map

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella re-export | [`Papers/arxiv_2407_14917.lean`](Papers/arxiv_2407_14917/) | Re-exports all four modules below |
| Sec. 2 (Notations) & Sec. 3 (Model Development, Eqs. 1–6) | [`PowerSystemModel.lean`](Papers/arxiv_2407_14917/PowerSystemModel.lean) | `oneVec`, `VecLe`, `vecL1Norm`, `polyhedronSet`, `IsPGMTrajectory`, `pgmClosedLoopCurrent`, `pcmVoltageSource`, `pcmCurrent`, `IsSoCTrajectory`, `socDiscreteStep`, `socPowerStep`, `ahThroughput`, `arrheniusCapacityLoss`, `capacityLossPct`, `loadVoltage`, `loadCurrent`, `IsSPSPowerBalanced` |
| Sec. 4 (Proposed Energy Management Method, Eqs. 7–10, 13–14) | [`CentralizedMPC.lean`](Papers/arxiv_2407_14917/CentralizedMPC.lean) | `mpcObjective`, `mpcFeasibleSet`, `mpcLagrangian`, `mpcExtendedLagrangian`, `mpcDualFun`, `socRollout`, `pgmConstraintSet`, `pcmConstraintSet`, `pcmUnitConstraintSet`, `quadMPCObjective`, `existsUnique_isMinOn_quadMPCObjective`, `pgmNodeMinimizer`, `pcmNodeMinimizer` |
| Sec. 4.1–4.3 (Distributed Formulation & Nodal Subproblems, Eqs. 10–14) | [`DistributedDualAscent.lean`](Papers/arxiv_2407_14917/DistributedDualAscent.lean) | `quadMPCDualFun`, `quadDualGrad`, `quadDualLipschitz`, `hasGradientAt_quadMPCDualFun`, `exists_dualOpt_strongDuality`, `dualAscentStep`, `dualAscentSeq`, `dualAscentSeq_fejer_monotone`, `tendsto_dualAscentSeq_primal_and_residual`, `exists_spsExample_strongDuality_and_convergence` |
| Sec. 5 (Numerical Simulation) & Sec. 6 (Conclusion) | [`WeightTradeoff.lean`](Papers/arxiv_2407_14917/WeightTradeoff.lean) | `singleNodeFeasibleSet`, `singleNodeQuadObj`, `discreteDeliveredEnergy`, `two_weight_tradeoff_ineq`, `batteryNormSq_anti_gamma`, `generatorDeviationSq_anti_beta`, `zohBatteryCurrent`, `capacityLossPct_zohBatteryCurrent_eq`, `interiorPowerSplitB`, `interiorPowerSplitG`, `exists_pulsedLoad_activeRamp_tradeoff_witness` |

## Building

```bash
lake build
```
