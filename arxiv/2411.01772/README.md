# Joint Optimization for Production Operations Considering Reworking (`arXiv:2411.01772v1`)

Lean 4 formalization of the mathematical model, structural propositions, performance indicators, and random-key decoding scheme from **Yilan Shen, Boyang Li, and Xi Zhang**, *Joint optimization for production operations considering reworking* (`arXiv:2411.01772v1`). Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations refer to the compiled LaTeX source `20240927-IISE-PAPER3.tex` (`arXiv:2411.01772v1`).

### 1. Proposition 1 & Appendix B: Strict Dominance Under Linear Degradation Increments

- **Source location**: Section 5.1, *Proposition 1* (lines 635–645), and Appendix B, Equations `(B.2)–(B.4)` (lines 1580–1586).
- **Note**: Appendix B derives `T_k^{So} - T_k^{So'} < 0` and `W_k^{So} - W_k^{So'} < 0` for the interchange `So` (shorter nominal duration `O_i < O_{i'}`) vs `So'` (longer job first) while assuming linear workload wear `y(p)` and additive environmental increments `g(p₁ + p₂) = g(p₁) + g(p₂)`. When the combined single-step degradation increment `degStep(p) = y(p) + g(p)` is linear (`degStep(p) = c * p`, e.g. `y(p) = μ * p` and mean/additive drift `g(p) = γ * p`), direct algebraic expansion shows that both total duration and final machine degradation are strictly invariant under swapping two consecutive jobs (`T_k^{So} = T_k^{So'}` and `W_k^{So} = W_k^{So'}`), rather than strictly decreasing (`< 0`). Moreover, if environmental drift is strictly concave (e.g. `g(p) = √p` with `ySlope = 0`), placing the shorter job first can strictly *increase* total completion duration. What strictly improves in the linear regime is the *first-job* completion time, the total flow time `p_first + T`, and the *intermediate* degradation state after the first job. Strict `< 0` reduction in `totalTime` and `finalState` holds when `degStep` is strictly superlinear (for instance quadratic `degStep(p) = α * p²` with `α > 0`, `η > 0`).
- **Lean counterexamples & amended statements**:
  - `Papers.arxiv_2411_01772.TwoJobPair.exists_counterexample_prop1_linear_degStep` (`Interchange.lean`) constructs an explicit `TwoJobPair` with `O₂ = 1.92 < 2.616 = O₁`, `η = 0.2 > 0`, `ySlope = 0.5`, and `envDrift(t) = 0.1 * t` where `P.totalTime P.O2 P.O1 = P.totalTime P.O1 P.O2` and `P.finalState P.O2 P.O1 = P.finalState P.O1 P.O2`.
  - `Papers.arxiv_2411_01772.TwoJobPair.exists_counterexample_prop1_concave_degStep` (`Interchange.lean`) exhibits `O₂ = 1 < 4 = O₁`, `η = 1 > 0`, `ySlope = 0`, and `envDrift = Real.sqrt` where `P.totalTime P.O1 P.O2 < P.totalTime P.O2 P.O1`.
  - Amended statements are proved in `proposition1_case1_linear`, `proposition1_case2_linear` (equality of `totalTime`/`finalState` plus strict flow-time and intermediate-degradation improvement), `proposition1_case1_superlinear`, and `proposition1_case2_superlinear` (strict `<` dominance for quadratic increments).

### 2. Proposition 1 (Condition 2): One-Sided Quality-Margin Inequality `(34)`

- **Source location**: Section 5.1, *Proposition 1* Condition (2), Equation `(34)` (`lines 640–642`), and Appendix B, Equations `(B.8)–(B.13)` (`lines 1608–1615`, where `(B.9)` at `line 1610` repeats `(34)`).
- **Note**: Condition (2) states the one-sided bound `ΔW_{i,k}(a_k + Γ_k ε_i) < ΔD_{i'}` (writing `ε_i` in place of `ε_{i'}` and omitting absolute values and sign alignment with `D - SL^{(+)}`). Even when `O₂ < O₁`, `T_swapped < T_orig`, `W_swapped < W_orig`, both jobs in the original order are conforming (`|D - SL^{(+)}| < ξ`), and the one-sided inequality `(W_{after 2} - Winit) * (a + Γ * ε₁) < ξ₁ - (D₁ - SL₁)` holds, a negative effective sensitivity `a + Γ * ε₁ < 0` can push `D₁'` below `SL₁ - ξ₁`, making the swapped job non-conforming (`q₁' = 0`). Replacing the one-sided bound with the two-sided margin `|(W' - W) * (a + Γ * ε)| < ξ - |D - SL^{(+)}|` suffices unconditionally.
- **Lean counterexample & amended statements**:
  - `Papers.arxiv_2411_01772.TwoJobPair.exists_counterexample_prop1_condition2_onesided` (`Interchange.lean`) constructs a `TwoJobPair` satisfying `O₂ < O₁`, strict total-time and final-degradation reduction, initial conformity of both jobs, and the one-sided inequality, yet yielding `qualityIndicator ... = 0` after interchanging.
  - Repaired absolute-value margin theorems are proved in `proposition1_case2_linear` and `proposition1_case2_superlinear`.

### 3. Table 9 Parameter `W_4^0` (`Appendix I`, equation prefix `D2`)

- **Source location**: `Table 9` in Appendix I (equation prefix `D2`, `line 1872` of `20240927-IISE-PAPER3.tex`).
- **Discrepancy & formalization note**: `Table 9` prints `W_4^0 = 0.99` alongside `L_4 = 0.315` and `W_{1..3}^0 = [0.1, 0.105, 0.11]`, so a literal reading of `0.99` places machine 4 above its CM failure threshold `L_4 = 0.315` prior to processing any job. In our concrete benchmark witness `benchmarkParams4` (`Model.lean`), `W_4^0` is instantiated as `0.099` (consistent with `[0.1, 0.105, 0.11, 0.099]` below `L_4 = 0.315`).

### 4. Formalization Notes on MILP Index Clarifications & Heuristic Scope

- **Index and summation disambiguations (`Section 4`, `Appendix A`)**:
  - Equations `(8)` and `(22)` print `∑_{i' ∈ N_k} z_{i'}` inside an outer sum indexed by `i'`, shadowing `i'`; in `Model.lean` (`IsFeasibleQRPSchedule.timing_seq`, `interJobElapsedTime`) this term is evaluated directly at the outer predecessor job index `i'`, consistent with `Table 1` (`line 277`) and Equations `(13)`, `(17)`, and `(19)`.
  - Equation `(19)` omits the group summation around `y_{i',g}` and sums `ΔW_{i,k}` inside the `x_{i',i}` sum; Equations `(23)` and `(30)` sum over `N` / `K` respectively, and `Model.lean` places each quantifier/summation on its intended indices (`degState_eq`, `quality_eq`, `pmGroupCost`, `maintCost`).
  - Appendix A Equations `(A.3)` and `(A.6)` (`lines 1544–1553`) relate the prefix PM count and suffix PM count since the most recent CM; `IsAppendixAPMCount` and `appendixAPMCount_eq_pmCountSinceCM` (`Model.lean`) align the boundary indexing strictly after the most recent CM so a CM on the terminal job resets `N^{pm}` to `0`, matching `(A.1)–(A.7)` and `pmCountSinceCM`.
- **Empirical / heuristic algorithm sections**: Section 5.3.1, Section 6 (Tables 4–8), and Algorithms 1–2 (Appendices G–H) describe EMODE evolutionary/local-search heuristics and Monte Carlo simulation experiments rather than deductive mathematical theorems, and are summarized in `README.md`.

## Source & Attribution

- **Title**: *Joint optimization for production operations considering reworking*
- **Author(s)**: Yilan Shen, Boyang Li, Xi Zhang
- **Copyright**: Copyright © 2024 Yilan Shen, Boyang Li, Xi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01772 (`arXiv:2411.01772v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All compiled mathematical definitions, MILP constraints, Appendix A `(A.1)–(A.7)` PM-count equations, structural propositions (`Proposition 1`, `Lemma 1`, `Proposition 2`), performance evaluation metrics (IGD, hypervolume, RPD), and random-key decoding properties strictly preceding `\end{document}` in `20240927-IISE-PAPER3.tex` (`arXiv:2411.01772v1`).
- **Unformalized empirical/heuristic sections**: The dynamic dual-module communication scheme (Section 5.3.1 / Appendix F), Monte Carlo simulation experiments and empirical benchmark tables (Section 6, Tables 4–8), and metaheuristic search procedures (EMODE DE/RE operators and local-search loops in Section 6 and Algorithms 1–2 in Appendices G–H) are heuristic algorithms and simulation studies rather than deductive mathematical theorems and are outside the formalized theorem scope.
- **Discrepancy notes**: Strict inequalities in Proposition 1 / Appendix B and the one-sided quality-margin inequality `(34)` require stronger hypotheses than stated in the compiled source; exact counterexamples, amended forms, `Table 9` entry `W_4^0 = 0.99`, and MILP summation/indexing clarifications are documented in `## Formalization Notes`.

## Module Mapping

| Source Section / Appendix | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root umbrella | [`Papers/arxiv_2411_01772.lean`](Papers/arxiv_2411_01772/) | Re-exports all five modules below |
| Sections 3–4, Appendix A, Table 9 in Appendix I (`D2`) | [`Model.lean`](Papers/arxiv_2411_01772/Model.lean) | `QRPParams`, `HasQRPStochasticLaws`, `exists_benchmark_stochasticLaws`, `totalDegradationIncrement`, `imperfectPM`, `qualityIndicator`, `procTimeOfState`, `QRPSchedule`, `interJobElapsedTime`, `IsScheduleDegRealization`, `IsFeasibleQRPSchedule`, `makespan`, `pmGroupCost`, `maintCost`, `reschedTriggerRate`, `reschedFitness`, `pmCountSinceCM`, `AppendixAPMCountVars`, `IsAppendixAPMCount`, `appendixAPMCount_eq_pmCountSinceCM`, `benchmarkParams4`, `benchmarkSchedule6x4`, `isFeasibleQRPSchedule_benchmark`, `maintWitnessSchedule4x2`, `isFeasibleQRPSchedule_maintWitness` |
| Section 5.1, Appendix B | [`Interchange.lean`](Papers/arxiv_2411_01772/Interchange.lean) | `staticFitness`, `staticFitness_qrpSchedule`, `idleSpacesOfType`, `idleSpacesOfType_qrp_eq`, `totalIdleSpaces`, `emodeNu`, `TwoJobPair`, `TwoJobPair.proposition1_case1_linear`, `TwoJobPair.proposition1_case2_linear`, `TwoJobPair.proposition1_case1_superlinear`, `TwoJobPair.proposition1_case2_superlinear`, `TwoJobPair.exists_counterexample_prop1_linear_degStep`, `TwoJobPair.exists_counterexample_prop1_concave_degStep`, `TwoJobPair.exists_counterexample_prop1_condition2_onesided` |
| Section 5.2, Appendix C | [`ActiveSchedule.lean`](Papers/arxiv_2411_01772/ActiveSchedule.lean) | `evalFitness`, `ParallelSystem`, `JobStep`, `ParallelSchedule`, `IsZeroIdle`, `toActiveSchedule`, `active_startTime_le`, `active_degBefore_le`, `active_procTime_le`, `active_compTime_le`, `active_finalDeg_le`, `active_makespan_le`, `exists_zeroIdle_isMinOn_makespan`, `toActiveSchedule_isMinOn_fixedSeq`, `qrp_timing_seq_tight_gap`, `qrpChainTightStart_le`, `exists_strict_makespan_improvement_zeroIdle` |
| Section 5.3.2, Appendix E | [`Maintenance.lean`](Papers/arxiv_2411_01772/Maintenance.lean) | `pmSuspensionRatio`, `InPMSuspensionPeriod`, `lifecycleFitness`, `PMDecision`, `proposition2_fitness_strict`, `exists_optimal_suspendPM_of_inPMSuspensionPeriod`, `proposition2_boundary_eq`, `proposition2_boundary_strict_of_ne`, `proposition2_converse_lt`, `exists_benchmark_inPMSuspensionPeriod`, `exists_benchmark_performPM_wins` |
| Appendix J (`D3`), Appendix K (`F`) | [`Metrics.lean`](Papers/arxiv_2411_01772/Metrics.lean) | `normalizedObj`, `igdMetric`, `igdMetric_eq_zero_iff`, `hvMetric`, `hvMetric_paretoFront_eq`, `rpdMetric`, `exists_metric_dominance_witness`, `RandomKeyIndividual`, `RandomKeyIndividual.decodeMachineJobs`, `RandomKeyIndividual.sum_length_decodeMachineJobs`, `RandomKeyIndividual.benchmarkRandomKey_decode_machine0` |
