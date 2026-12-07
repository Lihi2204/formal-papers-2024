# Performance Evaluation of Small Call Centres in a Transient Regime (`arXiv:2403.16399`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark Fackrell, Hritika Gupta, and Peter G. Taylor, *"Performance Evaluation
of Small Call Centres in a Transient Regime"* (`arXiv:2403.16399`, 2025-12-05), proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement and subscript discrepancies noted while formalizing the
compiled LaTeX source of `arXiv:2403.16399` (`2025-12-05` source revision, `main.tex` lines
1–1580), together with their formal counterexamples and amended formulations.

### Item 1: Post-completion state tuple in Section 2.4 (Equation (13))

- **Source location**: `arXiv:2403.16399` (`2025-12-05`), Subsection 2.4,
  Equation (13) (lines 436–440, `\mathbbm{E}(C_\delta(5,1,1,2,0)\mid T_0 = t)`).
- **Observation**: At state `(5, 1, 1, 2, 0)` in the benchmark two-level model (`k₁ = k₂ = 5`,
  `ℓ = 20`), Equation (13) writes the level-1 same-level service completion term as
  `p_{s1} V(4, 1, 1, 2, 0)`. Because `a₁ = 4 < 5 = k₁` while `a_q = 1 ≠ 0`, the tuple
  `(4, 1, 1, 2, 0)` violates the non-idling queue invariant `a₁ < k₁ → a_q = 0` defining `S_g`
  (Subsection 2.2, line 292). When a level-1 agent finishes service with `a_q = 1`, the waiting
  level-1 caller immediately enters service, yielding `(5, 1, 0, 2, 0) ∈ S_g` — as written
  immediately afterward in Equation (14) (`\label{eq:disc}`, line 445).
- **Lean witness & repair**: `not_memTwoLevelSpace_41120` in [`TwoLevelModel.lean`](Papers/arxiv_2403_16399/TwoLevelModel.lean)
  proves `¬ MemTwoLevelSpace table2CallCentre ⟨4, 1, 1, 2, 0⟩`, while `memTwoLevelSpace_51020` and
  `discCondStepVal_state51120` establish the repaired conditional step equation with
  `state51020 = (5, 1, 0, 2, 0)`.

### Item 2: Strict vs. inclusive threshold wording in Section 3 (Definition 1)

- **Source location**: `arXiv:2403.16399` (`2025-12-05`), Section 3,
  Definition 1 (`\label{Def}`, lines 500 and 506), compared with Section 4 (lines 596–613) and
  Appendix A (lines 1464–1492).
- **Observation**: Definition 1 phrases the overflow assignment rule as assigning a level `i - 1`
  caller to a level `i` agent when *"at least $\Theta_i$ level $i$ agents are available"*
  (`avail_i ≥ Θ_i`). Under a literal `avail_i ≥ Θ_i` rule, setting `Θ_i = k_i` still assigns
  overflow calls whenever all `k_i` agents are idle (`avail_i = k_i`), incompatible with the
  Section 4 upper bound `a_{i-1, 1} ≤ k_i - Θ_i` (`= 0` at `Θ_i = k_i`), and `Θ_i = 0` coincides
  with `Θ_i = 1` on every positive-availability state (`avail_i ≥ 1`). Section 4 and Appendix A
  consistently use the strict inequality `avail_i > Θ_i` (*"more than $\Theta_i$ level $i$ agents
  available"*, leaving at least `Θ_i` agents reserved after assignment).
- **Lean witness & repair**: `literalAtLeastReservation_discrepancy` in
  [`TwoLevelModel.lean`](Papers/arxiv_2403_16399/TwoLevelModel.lean) proves on `table2CallCentre` (`k₁ = k₂ = 5`) that the
  literal `≥ Θ₂` rule overflows at `(5, 0, 0, 0, 0)` when `Θ₂ = 5` and identifies `Θ₂ = 0` with
  `Θ₂ = 1`, whereas `ReservationPolicy` and `twoLevelReservationPolicy` (`avail_i > Θ_i`) preserve
  `a₂ ≤ k₂ - Θ₂` and separate `Θ₂ = 0` from `Θ₂ = 1` at `state50040 = (5, 0, 0, 4, 0)`.

### Item 3: Cross-trained occupancy offsets and boundary subscripts in Section 4.1, 4.5.4–4.5.6, and Appendices A–D

- **Source location**: `arXiv:2403.16399` (`2025-12-05`), Subsection 4.1 (Equations
  (16)–(18) and state-space bullets, lines 596–604), Subsections 4.5.4–4.5.5 (Equation (25), lines
  884, 901, 919–920), Appendix A (`\label{SubS:Transition}`, lines 1468, 1480–1481), Appendix B
  (`\label{laplace}`, Equation (33), line 1504), Appendix C (`\label{Ts1}`, Equation (36), line
  1525), and Appendix D (`\label{l2ap}` Equations (38)–(39), lines 1543, 1549; `\label{l1ap}`
  Equations (41)–(42), lines 1563, 1569).
- **Observation**:
  1. In the state-space lower bounds on `(a₁, b₁, c₁)` (lines 596–604, 884, 919–920) and several
     arrival/service indicator subscripts in Appendices A–C (lines 1468, 1480–1481, 1504, 1525),
     cross-trained occupancy offsets (`b₁` in `b - b₁`, `a₁` in `k₂ - a₁`, `c₁` in `c - c₁`, `b₁`
     in `k₃ - b₁`) are omitted. Without those offsets, positive-rate service completions can leave
     the literal state set `MemLiteralFourLevelSpace`.
  2. In Equation (25) for `ξ³` (Subsection 4.5.4, line 901), the level-4 service reassignment
     indicator writes `c + 1 - c₁ > k₃ - b₁` (counting the tagged caller via `+ 1`) rather than
     `c - c₁ > k₃ - b₁` (callers strictly ahead of the tagged caller). At the head of the queue
     (`c = 0`, `k₃ = b₁`), the `+ 1` indicator increments `c₁` to `1 > 0 = c`, exiting
     `MemLevel3Space`, whereas routing the tagged caller directly into service yields `1 / s`.
  3. In Appendix D.1 (Equations (38)–(39), lines 1543, 1549) and D.2 (Equations (41)–(42), lines
     1563, 1569), the immediate-service guards write `k₃ - Θ₃ > c + b₁` and `k₂ - Θ₂ > b + a₁`
     instead of `k₃ - Θ₃ > c - c₁ + b₁` and `k₂ - Θ₂ > b - b₁ + a₁`, and Equation (39) contains
     clerical typos (`b + 1 - b₁ > k₄ - c₁` for `b - b₁ > k₂ - a₁` and `g₄ - c₁` for `k₄ - c₁`).
- **Lean witnesses & repairs**:
  - `literalFourLevelSpace_not_invariant_table4Example1` in
    [`FourLevelState.lean`](Papers/arxiv_2403_16399/FourLevelState.lean) shows `⟨0, 0, 4, 1, 1, 1, 0⟩` lies in
    `MemLiteralFourLevelSpace table4Example1 zeroFourLevelThresholds` (`HasPositiveFourLevelParams`
    and `IsAdmissibleThresholds`), has positive `srvOverNext3` rate, and exits
    `MemLiteralFourLevelSpace`; `MemFourLevelSpace` and `memFourLevelSpace_iff_int_bounds` establish
    full transition invariance with the exact offsets.
  - `level3LiteralSrv4Subscript_not_mem_table4Example1` in
    [`TaggedWaitingTime.lean`](Papers/arxiv_2403_16399/TaggedWaitingTime.lean) shows on `table4Example1` with `Θ = (0, 0, 0)`
    that from `⟨2, 0, 0, 2⟩ ∈ MemLevel3Space`, the `+ 1` subscript produces
    `⟨2, 0, 1, 1⟩ ∉ MemLevel3Space`, whereas `level3SrvSameNext4` stays in `MemLevel3Space` and
    enters `isImmediate3`.
  - `level2LiteralImmediate_false_table4Example1` in
    [`TaggedWaitingTime12.lean`](Papers/arxiv_2403_16399/TaggedWaitingTime12.lean) shows on `table4Example1` with
    `Θ = (0, 0, 0)` that at `⟨0, 2, 0, 2, 1, 0⟩ ∈ MemLevel2Space`, an unreserved level-3 agent is
    free (`isImmediate2` holds), whereas `k₃ - Θ₃ > c + b₁` evaluates to `2 > 2` (`False`).

### Item 4: Shared-buffer blocking gate in reduced-projection waiting CDFs (Section 4.5.7)

- **Source location**: `arXiv:2403.16399` (`2025-12-05`), Subsection 4.5.7, Equations
  (28)–(30) (lines 940–945) and Equation (31) (lines 948–950).
- **Observation**: For caller levels `j ∈ {2, 3, 4}`, Equations (28)–(30) average the reduced-space
  tagged probabilities `Ξ^2_{a₁,b,b₁,c,c₁,d}`, `Ξ^3_{b₁,c,c₁,d}`, and `Ξ^4_{c₁,d}` across all
  `s = (a, a₁, b, b₁, c, c₁, d) ∈ S`. Because the system capacity `ℓ` is shared across all four
  levels (`a + b + c + d ≤ ℓ`, lines 588, 600, 1467–1469), an arriving caller of any level is
  blocked (`0` service probability) whenever `a + b + c + d = ℓ`, even when the reduced projection
  satisfies `a₁ + b + c + d < ℓ`, `b₁ + c + d < ℓ`, or `c₁ + d < ℓ`. Both the literal
  reduced-projection sums (`levelWaitingProbkProj`, `overallWaitingProbProj`) and the
  shared-capacity-gated probabilities (`levelWaitingProbk`, `overallWaitingProb`) are formalized,
  together with their exact boundary-capacity difference formulas.
- **Lean witness & repair**: `reducedProjection_unblocked_at_capacity_table4Example1` in
  [`UnconditionalWaiting.lean`](Papers/arxiv_2403_16399/UnconditionalWaiting.lean) constructs the valid full-capacity state
  `sFull = ⟨10, 2, 0, 0, 0, 0, 0⟩` on `table4Example1` (`ℓ = 10`, `Θ = (0, 0, 0)`), proves
  `sFull.1.totalCallers = P.ℓ` while `taggedWaitingProbk(proj_k(sFull)) = 1` for `k = 2, 3, 4`, and
  proves the strict inequalities `levelWaitingProbk < levelWaitingProbkProj` (`k = 2, 3, 4`) and
  `overallWaitingProb < overallWaitingProbProj` for every `T > 0` and `y ≥ 0`.

## Source & Attribution

- **Title**: *Performance Evaluation of Small Call Centres in a Transient Regime*
- **Author(s)**: Mark Fackrell, Hritika Gupta, Peter G. Taylor
- **Copyright**: Copyright © 2025 Mark Fackrell, Hritika Gupta, Peter G. Taylor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16399 (`arXiv:2403.16399v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

- **Analytical and Markov-process framework**: Formalizes the Poisson uniformization formula
  (Section 1, Equation (1)), the two-level embedded discrete-time and infinite-horizon discounted
  continuous-time Markov decision processes with damped value iteration (Section 2, Equations
  (2)–(15)), the general $\nu$-level hierarchical threshold reservation policy family (Section 3,
  Definition 1), the four-level seven-coordinate CTMC state space and conservative transition
  generator (Sections 4.1–4.2 and Appendix A, Equations (16)–(18)), the transient expected cost of
  losses and abandonments, cost-to-queue-wait proportionality, rational unilateral Laplace systems,
  and Abate–Whitt Euler numerical inversion convergence and Poisson aliasing error (Sections
  4.3–4.4 and Appendix B, Equations (19)–(22), (32)–(34)), expected state occupation times and
  uniform-arrival state distributions (Sections 4.5.1–4.5.2 and Appendix C, Equations (35)–(37)),
  conditional tagged-caller waiting-time distributions and piecewise rational Laplace systems across
  caller levels 1–4 (Sections 4.5.3–4.5.6 and Appendix D, Equations (23)–(26), (38)–(43)),
  unconditional per-level and overall waiting-time CDFs (Section 4.5.7, Equations (27)–(31)),
  infinite-horizon $y \to \infty$ eventual-service and loss/abandonment limits (Section 4.6.1), and
  existence of optimal admissible reservation threshold vectors (Section 4.6.2).
- **Empirical data and numerical table entries**: All exact rational/integer parameter sets from
  the paper's examples (`table2CallCentre` [Table 2], `table4Example1` [Table 6],
  `table6Example2` [Table 8], `table8DistExample` [Table 10], and `table9WaitingExample` [Table 11])
  and threshold-optimization existence theorems are formalized and jointly certified
  (`fourLevel_benchmark_suite_certified`), whereas empirical call-centre log statistics (Table 1)
  and numerical DP action / floating-point output tables (Tables 3–5, 7, 9, and 12–15) are outside
  symbolic proof scope (with asymptotic numerical Euler inversion certified via
  `tendsto_expectedAbandonLossEulerApprox_atTop`). Uncompiled `%`-commented draft lines in the TeX
  source are excluded.

## Section-to-Module Map

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 1, 4.3, 4.5 (Uniformization & CTMC Laplace engine) | [`FirstStepLaplace.lean`](Papers/arxiv_2403_16399/FirstStepLaplace.lean) | `poisson_uniformization`, `IsSubMarkovGenerator`, `ctmcResolvent`, `transientCost`, `transientCost_eq_firstStep_integral`, `occupationTime`, `arrivalStatePMF`, `killedWaitingProb`, `killedWaitingLaplace` |
| Sec. 2.1–2.4 (Two-level MDP & Bellman Eqs. (2)–(15)) | [`TwoLevelModel.lean`](Papers/arxiv_2403_16399/TwoLevelModel.lean) | `TwoLevelCallCentre`, `TwoLevelSpace`, `bellmanVal`, `discBellmanOp`, `contractingWith_discBellmanOp`, `discOptVal`, `exists_stationaryPolicy_eq_discOptVal`, `tendsto_dampedBellmanIter` |
| Sec. 3 (Reservation policies, Def. 1) | [`TwoLevelModel.lean`](Papers/arxiv_2403_16399/TwoLevelModel.lean) | `ReservationPolicy`, `ReservationPolicy.assignArrival`, `ReservationPolicy.assignCompletion`, `twoLevelReservationPolicy`, `literalAtLeastReservation_discrepancy` |
| Sec. 4.1–4.2, App. A (Four-level CTMC, Eqs. (16)–(18)) | [`FourLevelState.lean`](Papers/arxiv_2403_16399/FourLevelState.lean) | `FourLevelCallCentre`, `FourLevelThresholds`, `FourLevelState`, `MemFourLevelSpace`, `arrNext1`–`arrNext4`, `srvSameNext1`–`srvSameNext4`, `srvOverNext1`–`srvOverNext3`, `abNext1`–`abNext4`, `fourLevelGenerator`, `isMarkovGenerator_fourLevelGenerator` |
| Sec. 4.3–4.5.2, App. B–C (Cost, Euler, occupation) | [`FourLevelCost.lean`](Papers/arxiv_2403_16399/FourLevelCost.lean) | `expectedAbandonLossCost`, `expectedAbandonLossLaplace_eq_xi_div_psi`, `expectedAbandonLossCost_eq_sum`, `expectedLevelAbandonments_eq_mul_expectedCumulativeQueueWait`, `exists_optimal_cost_thresholds`, `tendsto_expectedAbandonLossEulerApprox_atTop`, `fourLevelOccupationLaplace_eq_xi_div_psi`, `fourLevelArrivalPMF`, `queueExceedanceProb_le_one` |
| Sec. 4.5.3–4.5.4, 4.6.1 (Levels 4 & 3 waiting, Eqs. (23)–(26)) | [`TaggedWaitingTime.lean`](Papers/arxiv_2403_16399/TaggedWaitingTime.lean) | `threeRegimeWaitingProb`, `threeRegimeWaitingLaplace`, `Level4Space`, `taggedWaitingProb4`, `taggedWaitingLaplace4_eq`, `eq_taggedWaitingLaplace4_of_piecewise`, `Level3Space`, `taggedWaitingProb3`, `taggedWaitingLaplace3_eq`, `eq_taggedWaitingLaplace3_of_piecewise`, `level3LiteralSrv4Subscript_not_mem_table4Example1` |
| Sec. 4.5.5–4.5.6, 4.6.1, App. D (Levels 2 & 1 waiting, Eqs. (38)–(43)) | [`TaggedWaitingTime12.lean`](Papers/arxiv_2403_16399/TaggedWaitingTime12.lean) | `Level2Space`, `taggedWaitingProb2`, `taggedWaitingLaplace2_eq`, `eq_taggedWaitingLaplace2_of_piecewise`, `level2LiteralImmediate_false_table4Example1`, `taggedWaitingProb1`, `taggedWaitingLaplace1_eq`, `eq_taggedWaitingLaplace1_of_piecewise` |
| Sec. 4.5.7, 4.6 (Unconditional CDFs & thresholds, Eqs. (27)–(31)) | [`UnconditionalWaiting.lean`](Papers/arxiv_2403_16399/UnconditionalWaiting.lean) | `levelWaitingProb1`–`4`, `overallWaitingProb`, `tendsto_overallWaitingProb_atTop`, `exists_optimal_overallWaitingProb_thresholds`, `reducedProjection_unblocked_at_capacity_table4Example1`, `fourLevel_benchmark_suite_certified` |

## Dependencies

- Depends on `Mathlib`, `TauCeti` (`TauCeti.Analysis.Matrix.Normed`,
  `TauCeti.Analysis.Normed.Algebra.Exponential`, `TauCeti.Probability.MarkovProcess.Generator`), and
  `PaperLib` (`PaperLib.LinearAlgebra.Matrix.Metzler`,
  `PaperLib.Probability.MarkovProcess.MatrixUniformization`,
  `PaperLib.Analysis.LaplaceTransform.AbateWhitt.Basic`,
  `PaperLib.Analysis.LaplaceTransform.AbateWhitt.Aliasing`,
  `PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier`,
  `PaperLib.Analysis.LaplaceTransform.EulerBinomialAcceleration`).
