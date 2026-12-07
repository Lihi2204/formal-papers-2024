# Formalization of `arXiv:2405.20912v6`

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Branch-Price-Cut-And-Switch Approach for Optimizing Team Formation and Routing for Airport Baggage Handling Tasks with Stochastic Travel Times*
- **Author(s)**: Andreas Hagn, Rainer Kolisch, Giacomo Dall'Olio, Stefan Weltge
- **Copyright**: Copyright © 2026 Andreas Hagn, Rainer Kolisch, Giacomo Dall'Olio, Stefan Weltge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.20912 (`arXiv:2405.20912v6`); arXiv econ.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, models, pricing and dominance theory,
branching and cutting-plane methods, operational feasibility check, worked examples, and
appendices of Hagn, Kolisch, Dall'Olio, and Weltge (`arXiv:2405.20912v6`) in Lean 4 inside
`namespace Papers.arxiv_2405_20912`.

Every compiled mathematical definition, lemma, theorem, corollary, algorithm, remark, and
worked example in `main_arxiv.tex` and `sections/*.tex` is formalized with zero `sorry`s
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Seven minor
repairable source discrepancies discovered during formalization are documented with concrete
counterexamples and sharp repaired theorems under `## Formalization Notes` below. Section 6
(`sections/computational_study.tex`) and Appendices H–J (`sections/appendix.tex`, including
Appendix J: *Details on Permutation Tests*) report empirical computational experiments,
instance-set tables, and statistical permutation-test details without mathematical theorem
statements.

## Upstream PaperLib Dependencies

Upstream `PaperLib` modules imported:

- `PaperLib.Optimization.IntegerProgramming.ChvatalGomory` (elementary Chvátal–Gomory closure)
- `PaperLib.Probability.Cdf.QuantileConvergence` (standard normal quantile `stdNormalQuantile`)

## Module Architecture

| Module | Paper Section(s) | Summary |
| --- | --- | --- |
| `Defs.lean` | §2 (`sections/problem_description.tex`), App. A (`sections/appendix.tex`) | `TaskRoutingProblem`, profiles, skill compositions, routes, time bins, delay penalties |
| `FinDist.lean` | §2, §5.2 | Finite-support discrete distributions on `ℕ` wrapping `Mathlib`'s `PMF ℕ` |
| `StochasticOrder.lean` | §2, §5.2 | Abel summation, first-order stochastic dominance (`FsdLe`), `startDist`/`stepDist`, quantiles/medians |
| `StochasticTiming.lean` | §2 (`sections/problem_description.tex`) | `StochasticTravelModel`, `IsBinFsdMonotone`, timing propagation, chance & extended time-window constraints, `TeamRoute`, expected route costs |
| `ArcPruning.lean` | §5.1 (`sections/solution_approach.tex`) | Dynamic median-bin & static all-bins arc-pruning soundness + literal counterexample |
| `ArcRemoval.lean` | §5.1 (`sections/solution_approach.tex`) | Repaired route-splitting soundness + two-part literal counterexample |
| `MasterProblems.lean` | §4 (`sections/models.tex`), App. B (`sections/appendix.tex`, Thm 1, Cor 1) | AMP, ARMP, DMP, DRMP, dual solutions, reduced costs, route finiteness, existence of binary optimal solutions |
| `MasterDominance.lean` | App. F (`sections/appendix.tex`, Thm 4, Cor 2, Rem 1) | DMP-to-AMP projection preserving feasibility & objective, Remark 1 counterexample & sharp `[0,1]` repair |
| `FeasibilityCheck.lean` | App. C–D (`sections/appendix.tex`, Alg 1, Thm 2) | Operational feasibility-check network-flow MIP, greedy flow construction, zero-slack proof for every feasible DMP solution, and zero-gap converse lift |
| `FeasibilityCheckCE.lean` | §4–5, App. C (`sections/models.tex`, `sections/appendix.tex`) | Boundary-overlap counterexample showing necessity of the no-zero-gap transfer guard in the AMP feasibility-check converse |
| `PricingNetwork.lean` | §5.1, §5.3 (`sections/solution_approach.tex`) | Pricing networks `\mathcal{G}^q` / `\mathcal{G}^{q,s}`, admissible arcs, dynamic arc weights = reduced costs |
| `PricingLabels.lean` | §5.2–5.3 (`sections/solution_approach.tex`) | `PricingLabel`, `SinkLabel`, label feasibility, `HasSafePerf`, unreset REFs, label–route conversions |
| `PricingDominance.lean` | §5, §5.2–5.3 (`sections/solution_approach.tex`, Defs 1–2) | BPCS node-switching state machine (`BPCS_flowchart.JPG`), v6 `initSingleTaskLeaveTime`, `DominatesAMP`/`DominatesDMP`, one-step & `IsBinFsdMonotone` suffix soundness |
| `PricingReset.lean` | §5.2 (`sections/solution_approach.tex`) | Literal, repaired direct-arc (triangle soundness), and all-predecessor `perf` reset REFs + counterexamples |
| `PricingAMPCounterexample.lean` | §5.2 (`sections/solution_approach.tex`) | Shared counterexample calculus + two-step multi-bin counterexample to multi-step `DominatesAMP` |
| `PricingDMPSoundness.lean` | §5.3 (`sections/solution_approach.tex`), App. E (`sections/appendix.tex`, Lemmas 1–2) | DMP dominance soundness under `IsBinFsdMonotone`, label transfer between `\mathcal{G}^{q,s}` and `\mathcal{G}^{q,\tilde{s}}`, Lemmas 1–2 |
| `PricingEquivalence.lean` | §5.3 (`sections/solution_approach.tex`), App. E (`sections/appendix.tex`, Lemma 3, Thm 3) | Repaired Appendix E Lemma 3 & Theorem 3 under `IsBinFsdMonotone`, general universe-polymorphic `PartitionedSPPRC` abstraction & instantiation |
| `PricingEquivalenceCE.lean` | App. E (`sections/appendix.tex`) | Counterexamples to literal Appendix E Lemma 3 & Theorem 3 (bin-dependent travel times; optimal-cost ties) |
| `AccelerationStrategies.lean` | §5.4 (`sections/solution_approach.tex`) | Leave-time containers, `Δ`-largest dual arc fallback, Decremental State Space Relaxation (DSSR) exactness |
| `BranchingStrategies.lean` | §5.5 (`sections/solution_approach.tex`, Rules 1–2) | Branching on task finish times (max unique cardinality / std dev / median cutoff) & tour count at time `τ*` |
| `VariableBranching.lean` | §5.5 (`sections/solution_approach.tex`, Rule 3) | Variable branching (`λ = 0` / `λ = 1`), forbidden-tour segment counting, forbidden-prefix dominance guard & necessity counterexample |
| `CuttingPlanes.lean` | §5.6 (`sections/solution_approach.tex`, Def 3) | Rank-1 CGCs, `elemCGClosure` bridge, literal `+u_i` counterexample & `-u_i`/partitioning repairs, telescoping REF, cut-augmented dominance under `IsBinFsdMonotone` |
| `HeuristicAndSAA.lean` | §5.7 (`sections/solution_approach.tex`), App. G (Ex 4) & App. K (`sections/appendix.tex`) | Early termination heuristic `\mathcal{R}^{D,H}`, uncountable backward-extension non-uniqueness, SAA 95% CI hybrid stopping criterion |
| `Examples.lean` | §2 (Ex 1), §5.2–5.3 (Ex 2–3) | Worked Examples 1, 2 (`ex_labelExtension.PNG`), 3 (`ex_dominance.PNG`), and unconditional non-degenerate joint non-vacuity witness |

## Statement Mapping

All declarations below reside in `namespace Papers.arxiv_2405_20912`.

| Paper Item (`main_arxiv.tex` / `sections/*.tex`) | Lean 4 Declaration(s) |
| --- | --- |
| §2 Problem formulation, profiles, skill comps (`sections/problem_description.tex`) | `TaskRoutingProblem`, `IsAssignableSkillComp`, `TaskRoutingProblem.skillComps`, `StochasticTravelModel`, `StochasticTravelModel.IsBinFsdMonotone`, `SatisfiesChanceConstraint`, `SatisfiesExtTimeWindow`, `IsFeasibleTeamRoute`, `TeamRoute`, `expectedRouteCost_nonneg` |
| §2 Example 1 (`sections/problem_description.tex`) | `example1_skillComps_eq`, `example1_skillComps_card` (`Examples.lean`) |
| §4 AMP / ARMP / DMP / DRMP (`sections/models.tex`) | `IsFeasibleAMP`, `IsFeasibleARMP`, `IsFeasibleDMP`, `IsFeasibleDRMP`, `DualSolution`, `ampReducedCost`, `dmpReducedCost` (`MasterProblems.lean`) |
| §5 BPCS framework (`sections/solution_approach.tex`, `BPCS_flowchart.JPG`) | `BPCSMasterMode`, `BPCSNodeState`, `bpcs_switch_soundness`, `bpcs_no_lift_of_binary_amp_infeasible` (`PricingDominance.lean`) |
| §5.1 Arc pruning (`sections/solution_approach.tex`) | `not_feasible_step_of_arcPruning`, `not_feasible_step_of_arcPruning_all_bins`, `arcPruning_literal_counterexample` (`ArcPruning.lean`) |
| §5.1 Arc removal (`sections/solution_approach.tex`) | `splitTeamRoute_feasible_and_eq_cost_of_arcRemoval`, `arcRemoval_literal_counterexample` (`ArcRemoval.lean`) |
| §5.1–5.3 Pricing networks & dynamic weights (`sections/solution_approach.tex`) | `PricingNode`, `pricingArcAllowed`, `pathWeight_eq_ampReducedCost`, `dmpPathWeight_eq_dmpReducedCost` (`PricingNetwork.lean`) |
| §5.2 Initialization, label extension & task-resource reset (`sections/solution_approach.tex`) | `initSingleTaskLeaveTime`, `PricingLabel`, `SinkLabel`, `extendLabelAMP`, `extendLabelAMPLiteral_counterexample`, `hasSafePerf_extendLabelAMPRepaired_of_triangle`, `hasSafePerf_extendLabelAMPResetAllPred` (`PricingDominance.lean`, `PricingLabels.lean`, `PricingReset.lean`) |
| §5.2 Example 2 (`sections/solution_approach.tex`, `ex_labelExtension.PNG`) | `example2_labelExtension` (`Examples.lean`) |
| §5.2 Definition 1 — AMP dominance (`sections/solution_approach.tex`) | `DominatesAMP`, `dominatesAMP_step_sound`, `dominatesAMP_close_sound`, `dominatesAMP_suffix_of_binMono`, `dominatesAMP_suffix_of_binInvariant` (`PricingDominance.lean`), `dominatesAMP_twoStep_counterexample_without_binInvariant` (`PricingAMPCounterexample.lean`) |
| §5.3 Definition 2 — DMP dominance (`sections/solution_approach.tex`) | `DominatesDMP`, `DominatesDMP.to_dominatesAMP`, `dominatesDMP_step_sound`, `dominatesDMP_suffix_sink_of_binMono`, `dominatesDMP_suffix_of_binMono`, `dominatesDMP_suffix_of_binInvariant` (`PricingDominance.lean`, `PricingDMPSoundness.lean`) |
| §5.3 Example 3 (`sections/solution_approach.tex`, `ex_dominance.PNG`) | `example3_dominanceComparison` (`Examples.lean`) |
| §5.3 General partitioned SPPRC (`sections/solution_approach.tex`) | `PartitionedSPPRC`, `PartitionedSPPRC.adjDom_transfer_iff`, `PartitionedSPPRC.adjDom_transfers_to_all_origDom`, `PartitionedSPPRC.attains_min_cost_on_part`, `disaggPricingPartitionedSPPRCOfBinMono`, `disaggPricingPartitionedSPPRC` (`PricingEquivalence.lean`) |
| §5.4 Acceleration strategies & DSSR (`sections/solution_approach.tex`) | `container_search_exactness`, `container_first_hit_exactness`, `delta_arc_fallback_exactness`, `dssr_exactness_of_elementary`, `dssr_nonneg_of_opt_elementary` (`AccelerationStrategies.lean`) |
| §5.5 Branching Rules 1–2 (`sections/solution_approach.tex`) | `branchTaskFinish_partition_of_unique_cover`, `trivial_branch_of_branchFinishTimes_card_le_one`, `nontrivial_branch_at_branchCutoffTime_of_two_le_card`, `isFeasibleAMP_satisfies_tourCount_branch`, `tourActiveAt_eq_sum_arcIndicators` (`BranchingStrategies.lean`) |
| §5.5 Branching Rule 3 (`sections/solution_approach.tex`) | `binary_route_branch_partition`, `forceRouteBranch_residual_amp`, `forceRouteBranch_residual_dmp`, `forbiddenSegmentCount_eq_length_add_one_iff`, `prefix_guard_preserves_nonforbidden`, `unguarded_prefix_dominance_cuts_optimal` (`VariableBranching.lean`) |
| §5.6 Rank-1 CGCs & Definition 3 (`sections/solution_approach.tex`) | `rank1CGC_literal_counterexample`, `rank1CGC_valid_amp`, `rank1CGC_valid_partitioning`, `rank1CGC_valid_dmp_switch`, `mem_elemCGClosure_satisfies_rank1CGC`, `routeCGCIncrements_telescoping`, `cgcExtendSuffixReturn_cost_eq_ampReducedCost`, `DominatesWithCGC`, `cgc_step_penalty_identity`, `dominatesWithCGC_step`, `dominatesWithCGC_suffix`, `dominatesWithCGC_suffix_teamRoute` (`CuttingPlanes.lean`) |
| §5.7 Early termination heuristic (`sections/solution_approach.tex`) | `heuristicColumnSet`, `isFeasibleDRMP_heuristic_of_rDmp`, `isFeasibleAMP_of_heuristicDMP`, `heuristic_feasible_of_singleSkill_rAmp` (`HeuristicAndSAA.lean`) |
| App. B Theorem 1 & Corollary 1 (`sections/appendix.tex`) | `exists_binary_optimal_amp`, `exists_binary_optimal_dmp` (`MasterProblems.lean`) |
| App. C–D Feasibility check, Alg. 1, Thm. 2 (`sections/appendix.tex`) | `AMPFeasCheckSol`, `DMPFeasCheckSol`, `constructDMPFeasCheckSol_isFeasible`, `constructDMPFeasCheckSol_obj_eq_zero`, `feasibilityCheck_zero_of_binaryDMP`, `feasibilityCheck_zero_of_dmp`, `exists_binaryDMP_of_ampFeasCheck_zero`, `exists_binaryDMP_of_isFeasibleAMP_feasCheck_zero` (`FeasibilityCheck.lean`), `ampFeasCheck_literal_lift_counterexample` (`FeasibilityCheckCE.lean`) |
| App. E Lemmas 1–2 (`sections/appendix.tex`) | `isFeasibleDMPLabel_transferLabelDMP`, `isFeasibleDMPSinkLabel_transferSinkLabelDMP`, `dominatesDMP_transferLabelDMP_iff`, `dominatesDMPSink_transferSinkLabelDMP_iff` (`PricingDMPSoundness.lean`) |
| App. E Lemma 3 & Theorem 3 (`sections/appendix.tex`) | `exists_le_sinkLabel_of_sublabel_dominated`, `sublabel_nondominated_of_unique_opt_binMono`, `sublabel_nondominated_of_unique_opt_binInvariant`, `exists_nondom_sink_cover`, `equivPricingNetworks_attains_min_cost` (`PricingEquivalence.lean`), `appendixE_no_binInvariant_counterexample`, `appendixE_tie_counterexample` (`PricingEquivalenceCE.lean`) |
| App. F Theorem 4, Corollary 2, Remark 1 (`sections/appendix.tex`) | `ampObj_projectToAMP`, `isFeasibleAMP_projectToAMP`, `ampLPObj_projectToAMPLP`, `isFeasibleAMPLP_projectToAMPLP`, `isFeasibleUnitAMPLP_projectToAMPLP_of_le_one`, `remark1_counterexample` (`MasterDominance.lean`) |
| App. G Example 4 (`sections/appendix.tex`) | `backwardCandDist_injective`, `backward_extension_uncountable` (`HeuristicAndSAA.lean`) |
| App. K SAA scenario count (`sections/appendix.tex`) | `saaNormalQuantile95_pos`, `SatisfiesSAACriterion95`, `saa_hybrid_criterion_prevents_false_rejection` (`HeuristicAndSAA.lean`) |
| Joint non-vacuity witness | `joint_intended_domain_non_vacuity` (`Examples.lean`) |

## Formalization Notes

During formalization of `arXiv:2405.20912v6` (`main_arxiv.tex` and `sections/*.tex`), seven
minor repairable discrepancies were identified where the literal compiled statement requires a
sharp refinement. Each entry below is paired with a formal counterexample theorem and a sharp
repaired theorem proved in `Papers/arxiv_2405_20912/` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Section 5.1 — Arc Pruning Bin Evaluation (`sections/solution_approach.tex`)

- **Source claim (`arXiv:2405.20912v6`, `sections/solution_approach.tex`, Section 5.1):** Task
  `j` cannot follow task `i` along any feasible route if, for every
  `t ∈ [ES_i + p_{i,q}, LF_i^e + p_{i,q}]`, `t + t_{i,j}^{k(t)}(ω_α) > LF_j - p_{j,q}` or
  `t + t_{i,j}^{k(t)}(ω_max) > LF_j^e - p_{j,q}`, where `k(t)` is the time bin containing `t`.
- **Observation:** Along a route, the travel-time bin for arc `(i, j)` is determined by the
  *median* finish time `\bar{F}_i` of task `i`, not independently at each point `t` in the support
  of `F_i`. When `minSupport F_i` lies in a slow time bin while `\bar{F}_i` lies in a faster time
  bin, the pointwise test using `k(t)` can hold for every `t ∈ [ES_i + p_{i,q}, LF_i^e + p_{i,q}]`
  even though arc `(i, j)` appears in a feasible route.
- **Formal counterexample:** `Papers.arxiv_2405_20912.arcPruning_literal_counterexample`
  (`Papers/arxiv_2405_20912/ArcPruning.lean`), constructed with equal-cardinality time bins and
  strictly positive distinct-arc deterministic travel times.
- **Sharp repair:** Soundness holds when the bin index is evaluated at `P.binOf prev.median`
  (`Papers.arxiv_2405_20912.not_feasible_step_of_arcPruning`) or statically when the pruning
  inequality holds across all bins `∀ b`
  (`Papers.arxiv_2405_20912.not_feasible_step_of_arcPruning_all_bins`,
  `Papers.arxiv_2405_20912.pricingArcAllowed` in `PricingNetwork.lean`).

### 2. Section 5.1 — Arc Removal Route-Splitting Condition (`sections/solution_approach.tex`)

- **Source claim (`arXiv:2405.20912v6`, `sections/solution_approach.tex`, Section 5.1):** If
  `ES_j - LF_i^e ≥ t_{i,d}^k(ω_γ) + t_{d,j}^k(ω_γ)` for all bins `k`, then replacing arc `(i, j)`
  by `(i, d)` and `(d, j)` splits any feasible route containing `(i, j)` into two feasible routes
  with the same total expected cost and no greater workforce usage at any time `τ ∈ T`.
- **Observation:** Two conditions are needed beyond the literal inequality:
  1. When `γ < 1`, bounding `(d, j)` by the `γ`-quantile `t_{d,j}^k(ω_γ)` rather than the
     worst-case travel time `t_{d,j}^k(ω_max)` does not guarantee that the second split route can
     meet the chance and extended time-window constraints at `j` for any depot leave time.
  2. Even with `γ = α = 1` and deterministic travel times, equality
     `ES_j - LF_i^e = t_{i,d} + t_{d,j}` forces the closed workforce-occupation intervals
     `[tl₁, tr₁]` and `[tl₂, tr₂]` of the two split routes to overlap at `τ = tr₁ = tl₂`,
     strictly exceeding the original route's workforce usage at `τ`.
- **Formal counterexample:** `Papers.arxiv_2405_20912.arcRemoval_literal_counterexample`
  (`Papers/arxiv_2405_20912/ArcRemoval.lean`), proving both failure modes on instances with
  strictly positive distinct-arc deterministic travel times.
- **Sharp repair:** `Papers.arxiv_2405_20912.splitTeamRoute_feasible_and_eq_cost_of_arcRemoval`
  (`ArcRemoval.lean`) establishes feasible, equal-cost, workforce-non-increasing splitting when
  direct arrival at `j` is clamped at `ES_j` across all bins and the depot round-trip satisfies
  strict `+ 1` interval separation using worst-case travel times on `(d, j)`.

### 3. Section 5.2 — Task-Resource Reset Rule (`sections/solution_approach.tex`)

- **Source claim (`arXiv:2405.20912v6`, `sections/solution_approach.tex`, Section 5.2):** When
  extending a label `L` to `v'`, the task resource `T_{v',i}^{perf}` (`i ≠ v'`) is reset to `1`
  if `F_{v'}^{L'}(ω_max) + t_{v',i}^k(ω_max) > LF_i^e - p_{i,q}` or
  `F_{v'}^{L'}(ω_max) + t_{v',i}^k(ω_α) > LF_i - p_{i,q}` for all bins `k`, in order to preserve
  dominance soundness without creating cycles.
- **Observation:**
  1. Testing the upper extreme `F_{v'}^{L'}(ω_max)` (and `t_{v',i}^k(ω_max)`) instead of the
     earliest possible finish time `minSupport F_{v'}^{L'}` (and deterministic/minimum travel
     time) can reset `T_{v',i}^{perf}` to `1` even though a direct revisit of `i` remains
     stochastically feasible. This breaks `HasSafePerf` and causes a label that already visited
     `i` to dominate and prune a label whose optimal feasible completion visits `i`.
  2. Even after replacing `ω_max` with `minSupport` and `detTravelTime` in the direct-arc test,
     a multi-hop detour `v' → k → i` can remain feasible when direct `v' → i` is infeasible unless
     travel times satisfy the triangle inequality.
- **Formal counterexamples:** `Papers.arxiv_2405_20912.extendLabelAMPLiteral_counterexample`
  (single-bin instance with `0 < α < 1`, strictly positive travel times, and triangle inequalities)
  and `Papers.arxiv_2405_20912.extendLabelAMPRepaired_needs_triangle_counterexample`
  (`Papers/arxiv_2405_20912/PricingReset.lean`).
- **Sharp repairs:**
  - Under triangle inequalities for deterministic and cross-bin worst-case travel times, the
    repaired direct-arc reset preserves `HasSafePerf`:
    `Papers.arxiv_2405_20912.hasSafePerf_extendLabelAMPRepaired_of_triangle` and
    `Papers.arxiv_2405_20912.hasSafePerf_extendLabelDMPRepaired_of_triangle`.
  - Without triangle inequalities, checking all potential predecessor arcs `u → i` preserves
    `HasSafePerf` unconditionally:
    `Papers.arxiv_2405_20912.hasSafePerf_extendLabelAMPResetAllPred` and
    `Papers.arxiv_2405_20912.hasSafePerf_extendLabelDMPResetAllPred`.
- **Minor arithmetic note in Example 2 (`sections/solution_approach.tex`, Section 5.2):** The
  problem setup of Example 2 defines `LF_1^e = 10` and `LF_3^e = 15`, while the reset calculation
  prints `15 - 3 = 12` for `LF_1^e - p_{1,q}` (instead of `10 - 3 = 7`). The task-resource reset
  of task `1` remains valid (`10 + t ≥ 10 > 7`) and is verified in
  `Papers.arxiv_2405_20912.example2_labelExtension` (`Examples.lean`).

### 4. Sections 5.2–5.3 & Appendix E — Multi-Step Dominance and Equivalent Pricing Networks (`sections/solution_approach.tex`, `sections/appendix.tex`)

- **Source claims (`arXiv:2405.20912v6`):**
  1. Definitions 1 and 2 (`sections/solution_approach.tex`, Sections 5.2–5.3) assert that
     requiring equal median finish times `\bar{F}_v^1 = \bar{F}_v^2` alongside first-order
     stochastic dominance and equal `ω_γ`-finish times ensures dominance propagates along label
     extensions.
  2. Appendix E Lemma 3 and Theorem 3 (`sections/appendix.tex`, Appendix E) assert that every
     sublabel of a minimum reduced-cost sink label `L*` in `\mathcal{G}^{q,s}` is non-dominated
     after transfer to `\mathcal{G}^{q,\tilde{s}}`, so transferring all non-dominated sink labels
     recovers `L*`.
- **Observations:**
  1. Equal medians `\bar{F}_v^1 = \bar{F}_v^2` guarantee identical travel-time bin selection on
     the *immediate* single-arc extension `(v, v')`, but after that extension `F_{v'}^1 ⪯_{FSD}
     F_{v'}^2` can yield strictly smaller median `\bar{F}_{v'}^1 < \bar{F}_{v'}^2` in a different
     time bin. When travel-time distributions vary across bins, a second extension can select a
     slower bin for `L¹` than for `L²`, violating both dominance and feasibility. This affects
     multi-step AMP/DMP dominance as well as literal Appendix E Lemma 3 and Theorem 3.
  2. Even when travel-time distributions are bin-invariant, literal Appendix E Lemma 3 fails when
     two distinct feasible routes tie for minimum reduced cost: a sublabel of one optimal sink
     label can be dominated by a competing sublabel that extends to an equally optimal route.
- **Formal counterexamples:**
  - `Papers.arxiv_2405_20912.dominatesAMP_twoStep_counterexample_without_binInvariant`
    (`PricingAMPCounterexample.lean`), with `numBins = 2` equal-cardinality bins and strictly
    positive distinct-arc deterministic travel times.
  - `Papers.arxiv_2405_20912.appendixE_no_binInvariant_counterexample` (with `numBins = 2`
    equal-cardinality bins and strictly positive distinct-arc deterministic travel times) and
    `Papers.arxiv_2405_20912.appendixE_tie_counterexample` (with equal-cardinality bins and
    strictly positive distinct-arc deterministic travel times) (`PricingEquivalenceCE.lean`).
- **Sharp repairs:**
  - Single-step dominance soundness holds unconditionally (`dominatesAMP_step_sound`,
    `dominatesAMP_close_sound` in `PricingDominance.lean`; `dominatesDMP_step_sound`,
    `dominatesDMP_close_sound` in `PricingDMPSoundness.lean`).
  - Multi-step suffix dominance soundness holds under time-bin first-order stochastic dominance
    monotonicity `StochasticTravelModel.IsBinFsdMonotone`
    (`∀ t₁ t₂, t₁ ≤ t₂ → ∀ u v, FinDist.FsdLe (M.travelTimeDist (P.binOf t₁) u v) (M.travelTimeDist (P.binOf t₂) u v)`,
    e.g., whenever `Monotone P.binOf` and `travelTimeDist` is FSD-nondecreasing across bins via
    `isBinFsdMonotone_of_monotone_binOf`, which implies `evalTaskSteps_fsdLe_of_binMono` and yields
    `dominatesAMP_suffix_of_binMono`, `dominatesDMP_suffix_sink_of_binMono`, and
    `dominatesDMP_suffix_of_binMono`), with `*_of_binInvariant` provided as immediate
    specializations when travel-time distributions are bin-invariant.
  - Under `IsBinFsdMonotone`, Appendix E Lemma 3 holds in no-worse-completion form even with cost
    ties (`Papers.arxiv_2405_20912.exists_le_sinkLabel_of_sublabel_dominated`) and in literal
    non-domination form when the optimal `(leaveTime, path)` is strictly unique
    (`Papers.arxiv_2405_20912.sublabel_nondominated_of_unique_opt_binMono`, with specialization
    `sublabel_nondominated_of_unique_opt_binInvariant`); Appendix E Theorem 3 instantiates
    `disaggPricingPartitionedSPPRCOfBinMono` and attains the exact global minimum reduced cost over
    all disaggregated team routes of profile `q`
    (`Papers.arxiv_2405_20912.exists_nondom_sink_cover`,
    `Papers.arxiv_2405_20912.equivPricingNetworks_attains_min_cost`, and the general
    `PartitionedSPPRC.attains_min_cost_on_part` in `PricingEquivalence.lean`).
  - Root single-task initialization `initSingleTaskLeaveTime` (`PricingDominance.lean`) follows
    the `v6` formula `\min \{t \in \mathcal{T} : t + t_{d,i}^{k(t)}(\omega_{\max}) \ge \mathrm{ES}_i\}`
    (`sections/solution_approach.tex`).

### 5. Section 5.6 — Rank-1 Chvátal–Gomory Cut Sign and REF Boundary (`sections/solution_approach.tex`)

- **Source claim (`arXiv:2405.20912v6`, `sections/solution_approach.tex`, Section 5.6):** For
  multipliers `u_i ∈ [0, 1)` and `u_{k,t} ≥ 0`, the inequality
  `∑_{(r,q)} ⌊∑_{i ∈ I^r} u_i + ∑_k ∑_τ b_{k,τ}^{r,q}(ω_γ) u_{k,t}⌋ λ_q^r ≤ ⌊∑_{i ∈ I^r} u_i + ∑_k N_k ∑_τ u_{k,t}⌋`
  is a valid rank-1 Chvátal–Gomory cut for the AMP (and remains valid when switching to the DMP).
- **Observation:** Besides the typographical unbound `i ∈ I^r` on the RHS (intended `i ∈ I`) and
  index `u_{k,t}` inside the `τ`-sum (intended `u_{k,τ}`), combining `+u_i ≥ 0` in a `≤`-cut with
  the `≥ 1` AMP task-covering constraints (`sections/models.tex`, Section 4.1) is invalid on
  binary feasible AMP solutions that cover tasks more than once: multiplying `−∑ λ_q^r ≤ −1` by
  `u_i ≥ 0` produces `−u_i`, not `+u_i`. In addition, the arc-wise CGC REF
  (`sections/solution_approach.tex`, Section 5.6) sums from `τ = F_v^L(ω_γ)` instead of
  `F_v^L(ω_γ) + 1`, which double-counts boundary instants shared by consecutive arcs.
- **Formal counterexample:** `Papers.arxiv_2405_20912.rank1CGC_literal_counterexample`
  (`Papers/arxiv_2405_20912/CuttingPlanes.lean`), showing a binary feasible two-task AMP solution
  violating the `+u_i` cut even with RHS `I` and `u_{k,τ}`.
- **Sharp repairs:**
  - With negated task multipliers `−u_i`, the rank-1 CGC is valid for every feasible AMP solution
    (`Papers.arxiv_2405_20912.rank1CGC_valid_amp`), lies in the elementary Chvátal–Gomory
    closure (`Papers.arxiv_2405_20912.mem_elemCGClosure_satisfies_rank1CGC`), and remains valid
    upon switching to the DMP (`Papers.arxiv_2405_20912.rank1CGC_valid_dmp_switch`).
  - The `+u_i` form is valid under exact set-partitioning (`= 1`) task constraints
    (`Papers.arxiv_2405_20912.rank1CGC_valid_partitioning`,
    `Papers.arxiv_2405_20912.rank1CGC_valid_dmp_switch_partitioning`).
  - Using `−u_i` in `cgcExtendTask` and summing over `[tl, F_0]` on the start arc and
    `[F_v^L(ω_γ) + 1, F_{v'}^{L'}(ω_γ)]` on subsequent arcs yields exact floor telescoping
    (`Papers.arxiv_2405_20912.routeCGCIncrements_telescoping`,
    `Papers.arxiv_2405_20912.cgcExtendSuffixReturn_cost_eq_ampReducedCost`) and, under
    `IsBinFsdMonotone` and nonnegative CGC workforce multipliers `uWork ≥ 0`, preserves
    cut-augmented dominance down to a dominating feasible `TeamRoute` (Definition 3,
    `dominatesWithCGC_step`, `dominatesWithCGC_suffix`, `dominatesWithCGC_suffix_teamRoute`).

### 6. Appendix F — Theorem 4 Proof `[0, 1]` Bound and Remark 1 (`sections/appendix.tex`)

- **Source claim (`arXiv:2405.20912v6`, `sections/appendix.tex`, Appendix F):** Given a feasible
  DMP solution `(\bar{λ}_{q,s}^r)`, the aggregated projection
  `\hat{λ}_q^r = ∑_{s ∈ S^q} \bar{λ}_{q,s}^r` satisfies `\hat{λ}_q^r ∈ {0, 1}`, and Remark 1
  states that when binary conditions are relaxed to `[0, 1]`, the dominance statement holds for
  any feasible solution of the `[0, 1]`-LP relaxation of the DMP.
- **Observation:** Because task-covering constraints are `≥ 1` (and the DMP has variables in `ℕ`,
  or `[0, 1]` in the unit LP relaxation), a feasible binary DMP (and `[0, 1]`-DMP-LP) solution
  can assign `\bar{λ}_{q,s₁}^r = \bar{λ}_{q,s₂}^r = 1` to two distinct skill compositions
  `s₁ ≠ s₂` of the same team route `(r, q)`. Its projection gives `\hat{λ}_q^r = 2 ∉ [0, 1]`, and
  no `[0, 1]`-bounded AMP-LP solution need achieve the same objective value.
- **Formal counterexample:** `Papers.arxiv_2405_20912.remark1_counterexample`
  (`Papers/arxiv_2405_20912/MasterDominance.lean`), with strictly positive distinct-arc
  deterministic travel times.
- **Sharp repairs:** Projection preserves feasibility and objective value in the `ℕ`-valued AMP
  (`Papers.arxiv_2405_20912.isFeasibleAMP_projectToAMP`,
  `Papers.arxiv_2405_20912.ampObj_projectToAMP`) and `ℝ_{≥ 0}`-valued AMP-LP
  (`Papers.arxiv_2405_20912.isFeasibleAMPLP_projectToAMPLP`,
  `Papers.arxiv_2405_20912.ampLPObj_projectToAMPLP`), matching the paper's actual `λ ∈ ℕ` and
  `λ ≥ 0` formulations (`sections/models.tex`, Sections 4.1–4.2). Preservation of the `[0, 1]`
  upper bound holds under the sharp condition `∀ tr, ∑_s lam(tr, s) ≤ 1`
  (`Papers.arxiv_2405_20912.isFeasibleUnitAMPLP_projectToAMPLP_of_le_one`).

### 7. Section 5 & Appendix C — Feasibility-Check Converse Boundary Overlap (`sections/models.tex`, `sections/solution_approach.tex`, `sections/appendix.tex`)

- **Source claim (`arXiv:2405.20912v6`, `sections/models.tex` Section 4.2, `sections/solution_approach.tex` Section 5, `sections/appendix.tex` Appendix C):**
  An integer AMP solution `(\bar{λ}_q^r)` passing the Appendix C operational feasibility check
  with zero slack lifts to a feasible DMP solution of equal objective value, where predecessor
  routes in the feasibility-check network are defined by the non-strict inequality
  `tr^{\tilde{r}} ≤ tl^r` (`sections/appendix.tex`, Appendix C).
- **Observation:** In the AMP and DMP workforce constraints (`sections/models.tex`, Sections
  4.1–4.2), a team route `(r, q)` occupies workers on the *closed* interval `[tl^r, tr^r]`.
  Because Appendix C (`sections/appendix.tex`) allows flow between consecutive routes with
  `tr^{\tilde{r}} = tl^r`, a single worker can chain through boundary-touching routes in a
  zero-slack feasibility-check solution even though closed-interval DMP workforce constraints
  double-count that worker at the boundary instant `τ = tr^{\tilde{r}} = tl^r`. On a four-task,
  two-skill instance with supply `(1, 1)` and adjacent intervals `[0, 3], [3, 6], [6, 9], [9, 12]`,
  a binary feasible AMP solution admits a zero-slack `AMPFeasCheckSol` while no feasible DMP
  solution exists at all.
- **Formal counterexample:** `Papers.arxiv_2405_20912.ampFeasCheck_literal_lift_counterexample`
  (`Papers/arxiv_2405_20912/FeasibilityCheckCE.lean`), with strictly positive distinct-arc
  deterministic travel times and equal-cardinality time bins.
- **Sharp repairs:** Excluding zero-gap tour transfers
  (`ρ.returnTime = r.leaveTime → sol.tourFlow k ρ r = 0`) restores the exact objective-preserving
  binary DMP lift (`Papers.arxiv_2405_20912.exists_binaryDMP_of_ampFeasCheck_zero`,
  `Papers.arxiv_2405_20912.exists_binaryDMP_of_isFeasibleAMP_feasCheck_zero` in
  `FeasibilityCheck.lean`, and `Papers.arxiv_2405_20912.bpcs_switch_soundness` in
  `PricingDominance.lean`), jointly witnessed in
  `Papers.arxiv_2405_20912.joint_intended_domain_non_vacuity` (`Examples.lean`).
