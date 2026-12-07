# A Penalty-Based Guardrail Algorithm for Non-Decreasing Optimization with Inequality Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical definitions, algorithms, propositions, proofs, and
application models from **arXiv:2405.01984v1**, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Penalty-Based Guardrail Algorithm for Non-Decreasing Optimization with Inequality Constraints*
- **Author(s)**: Ksenija Stepanovic, Wendelin Böhmer, Mathijs de Weerdt
- **Copyright**: Copyright © 2024 Ksenija Stepanovic, Wendelin Böhmer, Mathijs de Weerdt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.01984v1 (`arXiv:2405.01984v1`); arXiv math.OC / cs.AI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Formally verified**: Every mathematical definition, algorithm recurrence, proposition, proof,
  and domain model in `ecai.tex` (Sections 1, 3, 4, 5, and
  Appendices A–E) is formalized in `namespace Papers.arxiv_2405_01984` under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Empirical sections**: Section 6 (Figures 2–4, Tables 2–3) and the runtime/hyperparameter tables
  in Appendix E (Tables 6–8) report wall-clock timing and numerical solver experiments in Python /
  TensorFlow / SCIP / Gurobi rather than mathematical theorems, and are outside the scope of formal
  proof.

## Module Structure

- [`Papers/arxiv_2405_01984/Problem.lean`](Papers/arxiv_2405_01984/Problem.lean): Moving time-window extraction
  `windowVec`, constrained monotone optimization problem `MonotoneTimeProblem`, feasible-set
  bridge to `Optimization.penaltyFeasibleSet`, penalty and guardrail objectives `penaltyObj` and
  `guardrailPenaltyObj`, partial-derivative gradient `guardrailPenaltyGrad`, componentwise
  Euclidean nearest-point box projection `boxProj`, and iterates/invariants of Algorithm 1 and
  Algorithm 2.
- [`Papers/arxiv_2405_01984/Theory.lean`](Papers/arxiv_2405_01984/Theory.lean): Complete proofs of Proposition 1
  (feasible-set monotonicity of $\hat{J}$), Proposition 2 (stationarity equation and strict
  inequality constraint violation at local minima of $\hat{J}$), Proposition 3 (algebraic expansion,
  gradient nonpositivity, and non-decrease of the first unprojected and projected gradient descent
  steps under the guardrail update), and the outer-loop non-monotonicity bound.
- [`Papers/arxiv_2405_01984/Applications.lean`](Papers/arxiv_2405_01984/Applications.lean): Formalization of the district
  heating system model and simplified heat-delivery derivation (Appendices A and B), the unrolled
  recurrent deep neural network surrogate model built on `Optimization.Ficnn` (Appendix C), and
  the three-variable exponential benchmark problem with joint non-vacuity certificate and
  feasibility verification for all 20 Table 5 initial solutions (Appendices D and E).

## Source Correspondence

| Paper Item (`ecai.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2405_01984`) |
|:--- |:--- |
| Problem `(P)` (Section 1) | `windowVec`, `MonotoneTimeProblem`, `MonotoneTimeProblem.boxSet`, `MonotoneTimeProblem.feasibleSet`, `MonotoneTimeProblem.feasibleSet_eq_penaltyFeasibleSet`, `MonotoneTimeProblem.IsValid` |
| Penalty objective $\hat{J}(\mathbf{u})$ & projection $P_U$ (Section 3) | `MonotoneTimeProblem.penaltyObj`, `closedRealProj`, `boxProj`, `boxProj_mem`, `boxProj_sum_sq_le` |
| Algorithm 1 (Standard penalty-based method, Section 3) | `MonotoneTimeProblem.standardPenaltyStep`, `MonotoneTimeProblem.standardPenaltySeq`, `MonotoneTimeProblem.standardPenaltySeq_mem_boxSet`, `gdStoppingCriterion` |
| Algorithm 2 (Penalty-Based Guardrail Algorithm, Section 4) | `MonotoneTimeProblem.guardrailMargin`, `MonotoneTimeProblem.guardrailUpdate`, `MonotoneTimeProblem.pgaInnerSeq`, `MonotoneTimeProblem.pgaOuterStep`, `MonotoneTimeProblem.pgaOuterSeq`, `MonotoneTimeProblem.pgaOuterSeq_guardrail_nonneg`, `MonotoneTimeProblem.pgaOuterSeq_mem_boxSet` |
| Proposition 1 (Section 4, feasible-set monotonicity of $\hat{J}$) | `MonotoneTimeProblem.monotoneOn_penaltyObj_feasible`, `MonotoneTimeProblem.strictMonoOn_penaltyObj_feasible` |
| Proposition 2 (Section 4, constraint violation at minima of $\hat{J}$) | `MonotoneTimeProblem.last_partial_deriv_eq_of_isLocalMin`, `MonotoneTimeProblem.last_constraint_violated_of_isLocalMin`, `MonotoneTimeProblem.exists_constraint_violated_of_isLocalMin` |
| Definition 1 (Section 4, guardrail-shifted penalty function $\hat{J}'$) | `MonotoneTimeProblem.guardrailPenaltyObj`, `MonotoneTimeProblem.guardrailPenaltyObj_eq_penaltyObj_shifted` |
| Proposition 3 & outer-loop remark (Section 4) | `MonotoneTimeProblem.guardrailPenaltyObj_expansion`, `MonotoneTimeProblem.guardrailPenaltyGrad_nonpos_of_isLocalMin`, `MonotoneTimeProblem.first_gd_step_unprojected_ge`, `MonotoneTimeProblem.first_gd_step_projected_ge`, `MonotoneTimeProblem.pgaInnerSeq_one_ge`, `MonotoneTimeProblem.evalConstraint_first_gd_step_ge`, `MonotoneTimeProblem.guardrailUpdate_le_of_margin_nonneg` |
| District heating system & simplified model (Appendices A & B) | `DHSParams`, `benchmarkDHSParams`, `chpOperationalRegion`, `convex_chpOperationalRegion`, `isCompact_chpOperationalRegion`, `dhsOperationalCost`, `strictMono_dhsOperationalCost`, `producedHeat`, `deliveredHeat`, `pipeOutTempBeforeLoss`, `pipeOutTemp`, `simplifiedDeliveredHeat`, `simplifiedDeliveredHeat_eq_deliveredHeat` |
| DNN surrogate optimization model (Appendix C) | `dnnStepState`, `dnnUnrollState`, `dnnUnrollOutput`, `dnnUnrollState_eq_of_eq_lt`, `dnnUnrollOutput_eq_of_eq_le`, `monotone_dnnUnrollState`, `monotone_dnnUnrollOutput`, `monotone_dnnUnrollOutput_relu`, `prefixFromWindow`, `dnnWindowProblem`, `dnnWindowProblem_evalConstraint_eq`, `dnnWindowProblem_monotoneOn_penaltyObj_feasible`, `dnnWindowProblem_relu_monotoneOn_penaltyObj_feasible`, `dnnWindowProblem_isValid` |
| Three-variable exponential benchmark & Table 5 (Appendices D & E) | `expBenchmarkProblem`, `expBenchmarkProblem_isValid`, `expBenchmarkProblem_joint_certificate`, `table5InitialSolutions`, `expBenchmarkProblem_table5_all_feasible` |

## Formalization Notes

- **Explicit positive-derivative hypothesis in Proposition 2 (`last_constraint_violated_of_isLocalMin`, `exists_constraint_violated_of_isLocalMin`)**: The paper's proof of Proposition 2 uses $\partial J(\mathbf{u}) / \partial u_T > 0$ at a minimum $\mathbf{u}^*$, citing that $J$ is increasing. Because a smooth strictly increasing function can still have zero derivative at a stationary point (for example, $J_1(x) = \tanh(x^3)$, $f_1(x) = x$, $q_1 = 0$, $C = 1$ attains its unique global minimum at $x^* = 0$ with $f_1(0) \ge q_1$), the Lean formalization makes the positive-derivative condition `0 < deriv (P.J lastIdx) (uStar lastIdx)` (alongside `0 < T`) explicit. This matches the paper's proof step and holds automatically for all linear cost functions with positive price coefficients used in the paper's application domains.
- **Unconstrained / interior local minima in Propositions 2 and 3**: The paper's proofs of Propositions 2 and 3 rely on the first-order stationarity condition $\nabla \hat{J}(\mathbf{u}^*) = \mathbf{0}$. Accordingly, the Lean theorems formalize $\mathbf{u}^*$ as an unconstrained (or interior) local minimum `IsLocalMin (P.penaltyObj C) uStar`. On a constrained box $U = \prod_i U_i$ with active boundary constraints (e.g., $U = [0, \infty)$ where a minimum occurs at the boundary $u^* = 0$ with $\nabla \hat{J}(u^*) > 0$), $\nabla \hat{J}(\mathbf{u}^*) = \mathbf{0}$ need not hold and the conclusion of Proposition 2 can fail. Proposition 3's formalization additionally extends the paper's unprojected gradient step analysis to cover the Euclidean box-projected step `boxProj` (`first_gd_step_projected_ge`, `pgaInnerSeq_one_ge`).
- **Appendix B and Appendix C conventions**:
  - In Appendix B, `simplifiedDeliveredHeat_eq_deliveredHeat` proves the exact algebraic equivalence with the node-method delivered heat formula under the unit time-step convention `Δt = 1` from Table 4 (together with zero ambient and return temperatures).
  - In Appendix C, `dnnUnrollState` and `dnnUnrollOutput` implement the unrolled recurrent composition $s_{t+1} = g(s_t, \mathbf{u}_{t+1})$ and $y_{t+1} = f(s_{t+1}, \mathbf{u}_{t+1})$ (so at 0-indexed step $t$, `gNet` is applied $t + 1$ times and the outermost `gNet` and `fNet` share the same control window `uSeq t`). `dnnWindowProblem` instantiates `MonotoneTimeProblem T (T - 1)` directly via this unrolled recurrent composition over moving windows of width `n_w` (using outer window width `T - 1` and `prefixFromWindow` so all causal decisions $u_0, \dots, u_i$ needed by the unrolled state recursion are available at step $i$, proven equivalent to the moving-window unrolling by `dnnWindowProblem_evalConstraint_eq`), establishing Proposition 1 for any non-decreasing activation including `Real.relu` (`dnnWindowProblem_monotoneOn_penaltyObj_feasible`, `dnnWindowProblem_relu_monotoneOn_penaltyObj_feasible`), while `dnnWindowProblem_isValid` assumes a differentiable monotone activation `Differentiable ℝ σ` to satisfy the global differentiability field of `MonotoneTimeProblem.IsValid`.
