# Adaptive Optimization for Stochastic Renewal Systems (`arXiv:2401.07170v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael J. Neely, *"Adaptive Optimization for Stochastic Renewal Systems"* (`arXiv:2401.07170v1`, compiled from `adaptive-renewals-v11.tex`).

## Formalization Notes

The notes below record the statement discrepancies encountered while formalizing Michael J. Neely, *"Adaptive Optimization for Stochastic Renewal Systems"* (`arXiv:2401.07170v1`, compiled from `adaptive-renewals-v11.tex`), together with the repaired Lean 4 definitions/theorems and compiling counterexamples on genuine stochastic renewal systems.

1. **Direction of the reward-rate optimality-gap inequality (Eq. (11), Section I-B)**

   - **Printed statement (`arXiv:2401.07170v1`)**:
     For the maximization problem Eqs. (8)–(10) with optimal value $\theta^*$, Eq. (11) defines an $\varepsilon$-approximation with convergence time $d$ by
     $$\frac{\mathbb{E}[\overline{R}[m]]}{\mathbb{E}[\overline{T}[m]]} \le \theta^* + \varepsilon \quad \forall m \ge d.$$
   - **Discrepancy and counterexample**: Because the objective is maximized rather than minimized, an upper bound $\le \theta^* + \varepsilon$ does not ensure near-optimality: a policy earning zero reward can satisfy $\mathbb{E}[\overline{R}[m]] / \mathbb{E}[\overline{T}[m]] \le \theta^* + \varepsilon$ and $\mathbb{E}[\overline{Y}_i[m]] \le \varepsilon$ for every $m \ge 1$ while remaining bounded away from $\theta^*$. In [`Examples.lean`](Papers/arxiv_2401_07170/Examples.lean), `idlePolicy` on the variable-row system `exampleTaskSeq` achieves $\overline{R}[m] = 0$, $\overline{T}[m] = 1$, and $\overline{Y}_i[m] = -1$ against an optimal reward rate $\theta^* \ge 1$, satisfying the printed Eqs. (11)–(12) for $\varepsilon = 1/4$ and all $m \ge 1$, yet failing the maximization gap condition for every $d \ge 1$ (`example_converge1_upper_bound_counterexample`).
   - **Formalization**: The intended optimality-gap criterion matching Theorem 1 (Eq. (57)) and Section IV-C (Eq. (64)) is the lower bound
     $$\frac{\mathbb{E}[\overline{R}[m]]}{\mathbb{E}[\overline{T}[m]]} \ge \theta^* - \varepsilon \quad \forall m \ge d.$$
     This amended criterion is formalized in `IsEpsApproxWithConvTime` ([`Defs.lean`](Papers/arxiv_2401_07170/Defs.lean)) and proved for the adaptive algorithm in `alg_isEpsApproxWithConvTime`, `alg_isEpsApproxWithConvTime_alpha_one`, and `alg_isEpsApproxWithConvTime_zero_dim` ([`ConvergenceTime.lean`](Papers/arxiv_2401_07170/ConvergenceTime.lean)).

2. **Reversed auxiliary inequality in Corollary 1 (Section V)**

   - **Printed statement (`arXiv:2401.07170v1`)**:
     In Corollary 1, after defining $\eta = \frac{s / 2}{c^2 + c s / 6}$, $\rho = 1 - \eta s / 4$, and $d = \frac{(e^{\eta c} - \rho) e^{\eta \lambda}}{1 - \rho}$, the final sentence states *"Further, it holds that $s/2 \le c$, $e^{\eta c} \le \rho$, and $0 < \rho < 1$."*
   - **Discrepancy and counterexample**: Under the Slater condition with $n > 0$ penalty coordinates ($s > 0$), $s \le c$ implies $c > 0$ and $\eta > 0$, whence $e^{\eta c} > 1 > 1 - \eta s / 4 = \rho$. Thus $e^{\eta c} \le \rho$ fails for every Slater-feasible stochastic renewal system with $n > 0$ constraints (`cor1_printed_exp_le_rho_false`, concretely witnessed in `example_cor1_exp_le_rho_counterexample` in [`Examples.lean`](Papers/arxiv_2401_07170/Examples.lean)).
   - **Formalization**: The reversed inequality is a typographical swap of $\rho < e^{\eta c}$, which guarantees positivity of the numerator $e^{\eta c} - \rho$ in the definition of $d$ in Corollary 1. The true inequalities $s/2 \le c$, $0 < \rho < 1$, $\rho < e^{\eta c}$, and $0 < d$ are proved in `half_slater_le_c`, `constRho_mem_Ioo`, `constRho_lt_exp_constEta_mul`, and `constExpBoundD_pos` ([`Constraints.lean`](Papers/arxiv_2401_07170/Constraints.lean)).

## Source & Attribution

- **Title**: *Adaptive Optimization for Stochastic Renewal Systems*
- **Author(s)**: Michael J. Neely
- **Copyright**: Copyright © 2024 Michael J. Neely (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07170 (`arXiv:2401.07170v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries in Sections I–V and the Appendix of `arXiv:2401.07170v1` (excluding the empirical simulation plots and Monte Carlo curves in Section VI) are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Every declaration of this paper resides inside `namespace Papers.arxiv_2401_07170` and is stated on canonical Mathlib / TauCeti / PaperLib carriers (`EuclideanSpace ℝ (Fin (n + 2))`, `EuclideanSpace ℝ (Fin n)`, `MeasureTheory.Filtration`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.condExp`, `PaperLib.Probability.Martingale.PiecewiseExponentialDrift`, `PaperLib.Probability.Martingale.QueueDrift`, `PaperLib.Probability.StochasticApproximation.MartingaleNoise`, and `TauCeti.Probability.Independence.DisjointBlocks`).

See `## Formalization Notes` for two minor statement discrepancies in `arXiv:2401.07170v1` (Eq. (11) in Section I-B and Corollary 1 in Section V), together with compiling repairs and counterexamples.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2401_07170.lean`](Papers/arxiv_2401_07170/) | Umbrella export | Re-exports all 11 modules below |
| [`Defs.lean`](Papers/arxiv_2401_07170/Defs.lean) | Sections I-A–B, II-A–D (Eqs. (1)–(23)) | `TaskMatrix`, `vecDur`, `vecRew`, `vecPen`, `IsIIDRenewalSeq`, `historyMeasurableSpace`, `expectationSet`, `IsStochFeasible`, `IsEpsApproxWithConvTime`, `IsDetFeasible`, `IsDetOptimal`, `SlaterCondition` |
| [`VirtualQueues.lean`](Papers/arxiv_2401_07170/VirtualQueues.lean) | Sections III-A, III-C–D (Eqs. (24)–(34)) | `gammaMin`, `gammaMax`, `projInterval`, `virtualQueueQ`, `virtualQueueJ`, `queueIndicator`, `lyapunovL`, `lyapunovDrift`, `driftConstB` |
| [`Algorithm.lean`](Papers/arxiv_2401_07170/Algorithm.lean) | Sections III-F, IV, V (Eq. (43), constants) | `rowScore`, `selectOptRowIdx`, `gammaQuadObj`, `gammaStep`, `gammaQuadObj_pushback`, `algQ`, `algJ`, `algGamma`, `algDecision`, `algZ`, `measurable_alg*_history`, `constBeta1`, `constBeta2`, `constD1`, `constD2`, `constC1`, `constC2`, `constD0`, `constLambda`, `constEta`, `constRho`, `constExpBoundD` |
| [`ExpectationRegion.lean`](Papers/arxiv_2401_07170/ExpectationRegion.lean) | Sections I-A, II-C–D, Lemma 1, Appendix | `le_liminf_quality_of_limsup_qualityPenalty_nonpos`, `limsup_energy_div_dur_le_of_limsup_powerPenalty_nonpos`, `convex_expectationSet`, `isCompact_closure_expectationSet`, `exists_indep_decisionVec_condExp_eq`, `ae_tendsto_infDist_prefixAvg_closure_expectationSet`, `isStochFeasible_iff_exists_isDetFeasible`, `sSup_stochObj_eq_detOptimal` |
| [`DriftAnalysis.lean`](Papers/arxiv_2401_07170/DriftAnalysis.lean) | Sections III-C–E, III-G, IV-A (Lemmas 2, 3, 4, 6) | `windowAvg_vecPen_sub_queueIndicator_le`, `windowAvg_vecDur_sub_inv_gamma_le`, `lyapunovDrift_le`, `algGamma_pushback_div_le`, `alg_drift_plus_penalty_le`, `algJ_le_mul_beta`, `lyapunovL_alg_le` |
| [`ExpectedDrift.lean`](Papers/arxiv_2401_07170/ExpectedDrift.lean) | Section III-H (Lemma 5, Eq. (49)) | `condExp_alg_drift_plus_penalty_le_of_mem_expectationSet`, `condExp_alg_drift_plus_penalty_le_of_isDetFeasible`, `condExp_alg_drift_plus_penalty_le` |
| [`RewardGuarantee.lean`](Papers/arxiv_2401_07170/RewardGuarantee.lean) | Sections IV-B–C (Theorem 1, Eq. (57), Section IV-C) | `alg_window_reward_ratio_ge`, `alg_window_reward_ratio_zero_q`, `c1_div_sqrt_add_c2_mul_sqrt_eq_iff`, `alg_window_reward_ratio_eps`, `alg_window_reward_ratio_eps_alpha_one`, `alg_window_reward_ratio_eps_alpha_tuned` |
| [`SamplePathReward.lean`](Papers/arxiv_2401_07170/SamplePathReward.lean) | Section IV-D (Lemma 7) | `ae_liminf_alg_reward_ratio_ge_of_isDetFeasible`, `ae_liminf_alg_reward_ratio_ge` |
| [`Constraints.lean`](Papers/arxiv_2401_07170/Constraints.lean) | Section V (Theorem 2, Corollary 1, Theorem 3, Section V-A) | `abs_algZ_succ_sub_le`, `condExp_algZ_succ_sub_le`, `constRho_lt_exp_constEta_mul`, `condExp_exp_algZ_le`, `three_mul_sq_div_four_constD0_le`, `max_inv_eps_eq_inv_eps`, `condExp_windowAvg_alg_vecPen_le`, `condExp_windowAvg_alg_vecPen_le_mul_eps`, `integral_windowAvg_alg_vecPen_le_mul_eps`, `unprojectedQueueQ`, `windowAvg_vecPen_le_unprojectedQueueQ_sub_div` |
| [`ConvergenceTime.lean`](Papers/arxiv_2401_07170/ConvergenceTime.lean) | Section I-B, Theorems 1 & 3 combined | `condExp_windowAvg_alg_vecPen_le_mul_eps_of_max`, `integral_windowAvg_alg_vecPen_le_mul_eps_of_max`, `alg_isEpsApproxWithConvTime`, `alg_isEpsApproxWithConvTime_alpha_one`, `alg_isEpsApproxWithConvTime_zero_dim` |
| [`Examples.lean`](Papers/arxiv_2401_07170/Examples.lean) | Joint satisfiability and counterexamples | `exampleSpace`, `exampleMeasure`, `exampleTaskSeq`, `example_isIIDRenewalSeq`, `example_numRows_two_and_three`, `example_slaterCondition`, `example_exists_isDetOptimal_pos`, `example_alg_satisfies_main_guarantees`, `cor1_printed_exp_le_rho_false`, `example_cor1_exp_le_rho_counterexample`, `example_converge1_upper_bound_counterexample` |
