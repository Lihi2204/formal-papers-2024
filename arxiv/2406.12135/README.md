# Patient Assignment and Prioritization for Multi-Stage Care with Reentrance (`arXiv:2406.12135v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, structural lemmas, threshold analysis, and heuristic assignment rules from Wei Liu, Mengshi Lu, and Pengyi Shi, *Patient Assignment and Prioritization for Multi-Stage Care with Reentrance* (`arXiv:2406.12135v1`), formalized inside `namespace Papers.arxiv_2406_12135` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record discrepancies encountered when formalizing compiled statements from Wei Liu, Mengshi Lu, and Pengyi Shi, *Patient Assignment and Prioritization for Multi-Stage Care with Reentrance* (`arXiv:2406.12135v1`, `winter_simu2024_online.tex`).

### 1. Theorem 3 and Equation (2) under Stage-Dependent Service Times

- **Source location (`arXiv:2406.12135v1`)**: Section 3.1 (Theorem 3) and Appendix B.2 (Proof of Theorem 3, Equation (2)), under the deterministic stage-dependent two-patient setup of Section 3.1 and Appendix B.2.
- **Statement in the paper**: Equation (2) asserts that for $0 < i \le j$, the per-stage waiting times satisfy the swap identities $W_{1,1,ns,l} = W_{2,2,ns,l}$ and $W_{1,2,ns,l} = W_{2,1,ns,l}$ for all $1 \le l \le i$. Using Equation (2) and Lemma 2, Appendix B.2 concludes $c_2(0) \ge c_1(0)$, $c_2(1) \le c_1(1)$, and Theorem 3: existence of $\hat{a} \in [0, 1]$ such that $c_1(a) \le c_2(a)$ for $a \le \hat{a}$ and $c_2(a) \le c_1(a)$ for $a > \hat{a}$.
- **Note**: Under the paper's general stage-dependent deterministic service-time setup, Equation (2), $c_2(1) \le c_1(1)$, and the existence of a threshold $\hat{a} \in [0, 1]$ do not hold in full generality. Specifically, in system $s_1$ patient 1 has already exited after stage $i$ and cannot delay or be delayed by patient 2's stages $k > i$, whereas in system $s_2$ patient 2 re-enters stage $i + 1$ and takes priority over patient 1's remaining needy visit if their arrival times cause patient 1 to queue behind patient 2's $(i + 1)$-th needy service.
- **Lean counterexample (`Papers/arxiv_2406_12135/Threshold.lean`)**:
  - Schedule `counterexampleSched` (`i = 2`, `j = 3`, `serviceNeedy = ![2, 1, 10]`, `serviceContent = ![2, 1]`), whose durations are all strictly positive (`counterexampleSched_serviceNeedy_pos`, `counterexampleSched_serviceContent_pos`) and satisfy the paper's deterministic two-patient assumptions.
  - Exact simulated waiting vectors (`runSystem1_counterexampleSched_waitNeedy1`, `runSystem1_counterexampleSched_waitNeedy2`, `runSystem2_counterexampleSched_waitNeedy1`, `runSystem2_counterexampleSched_waitNeedy2`): in `s₁`, patient 1 waits `(0, 0)` and patient 2 waits `(2, 0, 0)`; in `s₂`, patient 1 waits `(2, 10)` and patient 2 waits `(0, 0, 0)` because on stage 2 patient 1 waits `10` time units behind patient 2's third needy stage.
  - `counterexample_eq3_refuted`: $W_{2,1,ns,2} = 10 \neq 0 = W_{1,2,ns,2}$, giving a counterexample to Equation (2).
  - `counterexample_cost_diff`: $c_2(a) - c_1(a) = 2 \cdot 2^a + 10 - 2 \cdot 3^a$.
  - `counterexample_one_refuted`: $c_2(1) - c_1(1) = 8 > 0$, so $c_1(1) < c_2(1)$ (counterexample to $c_2(1) \le c_1(1)$).
  - `counterexample_threshold_refuted`: no $\hat{a} \in [0, 1]$ satisfies $c_2(a) \le c_1(a)$ for all $a > \hat{a}$ (evaluated at $a = 3/2 > 1 \ge \hat{a}$, where $c_2(3/2) > c_1(3/2)$).
- **Repairs formalized (`Papers/arxiv_2406_12135/Threshold.lean`)**:
  1. **Explicit waiting-time swap hypothesis (`WaitingSwaps`)**: `totalCost1_le_totalCost2_zero` and `totalCost2_le_totalCost1_one` prove $c_1(0) \le c_2(0)$ and $c_2(1) \le c_1(1)$ whenever `WaitingSwaps` holds alongside Lemma 2's hypotheses.
  2. **Constant stage-duration specialization (`TwoPatientSchedule.ofConst`)**: `waitingSwaps_ofConst` verifies `WaitingSwaps` whenever `0 < i ≤ j`, `0 ≤ sNs`, and `0 < sCs`, and `theorem3_const_threshold` (together with the strict crossing result `theorem3_const_threshold_strict`) proves Theorem 3 across all $a \in [0, \infty)$ for every constant-duration schedule `TwoPatientSchedule.ofConst i j sNs sCs` (`0 < i ≤ j`, `0 ≤ sNs`, `0 ≤ sCs`), with $\hat{a} = 1$ when $s_{cs} = 0$, $\hat{a} \in (0, 1)$ when $0 < s_{cs} < s_{ns}$, and $\hat{a} = 0$ when $s_{ns} \le s_{cs}$ ($s_{cs} > 0$).

### 2. Minor Display Omission in Appendix B.2 Departure Identity

- **Source location (`arXiv:2406.12135v1`)**: Appendix B.2 (Proof of Theorem 3).
- **Note**: The intermediate display writes $\sum_{l=1}^j W_{m,2,ns,l} + \sum_{l=1}^j S_{m,2,ns,l} = D_{m,2,ns,j}$ without the content-stage sum $\sum_{l=1}^{j-1} S_{m,2,cs,l}$ (`runSystem_departNeedy2_eq_sum`). Because $S_{1,2,cs,l} = S_{2,2,cs,l}$ under the coupled two-patient schedule, the content-stage sum cancels between $s_1$ and $s_2$, and the deduced inequality $\sum_{l=1}^j W_{2,2,ns,l} \le \sum_{l=1}^j W_{1,2,ns,l}$ (`sum_waitNeedy2_s2_le_s1`) holds as stated.

## Source & Attribution

- **Title**: *Patient Assignment and Prioritization for Multi-Stage Care with Reentrance*
- **Author(s)**: Wei Liu, Mengshi Lu, Pengyi Shi
- **Copyright**: Copyright © 2024 the author(s) (retained under the source license below).
- **Source**: https://arxiv.org/abs/2406.12135 (`arXiv:2406.12135v1`, submitted 2024-06-17); arXiv math.OC (2024), compiled source `winter_simu2024_online.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):
  - **Section 2**: Discrete-time queueing network parameters $(\alpha, \beta, \gamma, \theta)$ (`CareParameters`), traffic-intensity stability condition (`CareParameters.IsStable`), needy/content state space (`NurseQueueState`, `CareUnitState`), nonlinear holding cost $h(r, a) = r^a$ (`holdingCost`), finite-support transition laws (`bernoulliBoolPMF`, `binomialFinPMF`, `uniformFinsetPMF`, `arrivalPMF`, `singleNurseEndStepPMF`), and single-nurse trajectory distributions (`singleNurseTrajPMF`, `nurseExpectedCost`).
  - **Section 3 & Appendix B (Lemma 1)**: Admissible priority rules (`isAdmissiblePriority`), shortest-first $\pi^1$ (`shortestFirstAction`) and longest-first $\pi^2$ (`longestFirstAction`), and **Lemma 1** establishing monotonicity and convexity of `nurseExpectedCost` in $a$ for any $a$-independent policy (`monotone_nurseExpectedCost`, `convexOn_nurseExpectedCost`).
  - **Section 3.1 & Online Companion (Lemma 2)**: Deterministic non-preemptive two-patient clearing simulation (`TwoPatientSchedule`, `runSystem1`, `runSystem2`, `totalCost1`, `totalCost2`), Lyapunov departure bounds, phase-1 lockstep swap equivalence, and **Lemma 2** (`lemma2_discharge_sequence`: $D_{1,1,ns,i} \le D_{2,1,ns,i} \le D_{1,2,ns,j}$ and $D_{1,1,ns,i} \le D_{2,2,ns,j} \le D_{1,2,ns,j}$ for all $0 < i \le j$ and nonnegative durations).
  - **Section 3.1 & Appendix B.2 (Theorem 3)**: Monotonicity and convexity of `totalCost1` and `totalCost2` in $a$, the Lemma 2 wait-sum inequality (`sum_waitNeedy2_s2_le_s1`), the Appendix B.2 inequalities at $a = 0$ (`totalCost1_le_totalCost2_zero`) and $a = 1$ (`totalCost2_le_totalCost1_one`) under explicit `WaitingSwaps`, an explicit counterexample (`counterexampleSched`) showing that Equation (2), $c_2(1) \le c_1(1)$, and global threshold existence on $[0, 1]$ fail for general stage-dependent deterministic schedules, and a complete sharp **Theorem 3** on $[0, \infty)$ for constant stage-duration schedules `TwoPatientSchedule.ofConst` (`theorem3_const_threshold`, `theorem3_const_threshold_strict`, with `waitingSwaps_ofConst`).
  - **Section 4**: Multi-nurse finite-horizon assignment MDP (`assignArrivalPMF`, `unitEndTransitionPMF`, `unitTrajPMF`, `unitExpectedCost`), monotonicity and convexity of `unitExpectedCost` in $a$, Heuristic 1 (`heuristic1Score`, `heuristic1PMF`), Heuristic 2 (`cumulativeHoldingCost`, `heuristic2Score`, `heuristic2PMF`), uniform baseline (`baselineAssignmentPMF`), uniform tie-breaking support characterizations (`argminUniformPMF`), and $I = 2, R = 5$ policy-divergence and non-vacuity witnesses matching Section 5 parameters (`section5CareParameters`).
- **Not formalized (empirical/simulation sections)**: Section 5 and Appendix A present numerical simulation studies with empirical plots (whose figure files are not included in the arXiv source archive) and no formal theorems; the formalization verifies stability and non-vacuity on the Section 5 parameters (`section5CareParameters_isStable_two`, `witnessNurseExpectedCost_pos`, `witnessUnit_section5_summary`) rather than re-running numerical simulations.
- **Formalization notes**: See [Formalization Notes](#formalization-notes) for full details and Lean references on Theorem 3 and Equation (2) under stage-dependent schedules.

## Module-to-Section Mapping

| Module | Paper Section(s) | Main Results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2406_12135/Defs.lean) | Sections 2–3, Table 1 | `CareParameters`, `IsStable`, `NurseQueueState`, `holdingCost`, `singleNurseTrajPMF`, `nurseExpectedCost`, `shortestFirstAction`, `longestFirstAction` |
| [`Priority.lean`](Papers/arxiv_2406_12135/Priority.lean) | Section 3, Appendix B, Section 5 | Lemma 1 (`monotone_nurseExpectedCost`, `convexOn_nurseExpectedCost`), Section 5 `R = 5` witnesses (`section5CareParameters_isStable_two`, `witnessNurseExpectedCost_pos`) |
| [`Assignment.lean`](Papers/arxiv_2406_12135/Assignment.lean) | Section 4, Section 5.2 | Multi-nurse MDP (`unitTrajPMF`, `unitExpectedCost`), `monotone_unitExpectedCost`, `convexOn_unitExpectedCost`, `heuristic1PMF`, `heuristic2PMF`, `baselineAssignmentPMF`, `argminUniformPMF` API, 2-nurse `R = 5` divergence witness |
| [`TwoPatient.lean`](Papers/arxiv_2406_12135/TwoPatient.lean) | Section 3.1, Online Companion | `TwoPatientSchedule`, `runSystem1`, `runSystem2`, `totalCost1`, `totalCost2`, Lemma 2 (`lemma2_discharge_sequence`), `runSystem1_waitNeedy2_eq_zero_of_ge` |
| [`Threshold.lean`](Papers/arxiv_2406_12135/Threshold.lean) | Section 3.1, Appendix B.2 | `sum_waitNeedy2_s2_le_s1`, `WaitingSwaps`, `totalCost1_le_totalCost2_zero`, `totalCost2_le_totalCost1_one`, `counterexampleSched` refutations, `waitingSwaps_ofConst`, `theorem3_const_threshold`, `theorem3_const_threshold_strict` |
| [`arxiv_2406_12135.lean`](Papers/arxiv_2406_12135/) | Root export | Re-exports all five modules inside `namespace Papers.arxiv_2406_12135` |
