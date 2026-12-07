# Formalization of `arXiv:2409.12436`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, formulations, Benders decomposition cuts,
statistical gap-estimation results, and structural insights in *Approximate Resolution of
Stochastic Choice-based Discrete Planning*.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source
`Manuscript.tex` of Jiajie Zhang, Yun Hui Lin, and Gerardo
Berbeglia, *Approximate Resolution of Stochastic Choice-based Discrete Planning*
(`arXiv:2409.12436`), together with verified counterexamples in
`Papers/arxiv_2409_12436/Errata.lean` and amended theorems in
`Papers/arxiv_2409_12436/BendersFractional.lean`.

All counterexamples below are constructed on genuine 3-option constrained assortment optimization
(`[CAOP]`) instances (`Option (Fin 2)` with cardinality bound `τ = 2`, strictly distinct utilities,
strictly distinct rewards, and nontrivial discrete decision space `|Ω| ≥ 2`) satisfying every
standing assumption of the paper.

---

### 1. Proposition 3: Critical-Item Equality Condition

- **Source location**: Section 3.2.2, Proposition 3 (lines 508–516) and
  Appendix A.1.3 (lines 1685–1708) of `arXiv:2409.12436`.
- **Published statement**: Options are sorted in descending reward order
  $r_{i\pi_0} > r_{i\pi_1} > \cdots > r_{i\pi_{|\mathcal{J}|-1}}$, and the critical item $j_i^*$
  is specified by
  $$\sum_{j' = 1}^{j_i^* - 1} \bar{\beta}_{i\pi_{j'}} < 1 = \sum_{j' = 1}^{j_i^*} \bar{\beta}_{i\pi_{j'}}.$$
- **Note**: For a general fractional solution $\bar{\bs{x}} \in \Omega'$ where
  $\sum_{j \in \mathcal{J}} \bar{\beta}_{ij} \ge 1$ (so $[\mathbf{nSP}_i]$ is feasible), the
  cumulative weights $\sum_{t \le k} \bar{\beta}_{i\pi_t}$ typically jump strictly across $1$
  rather than hitting $1$ with exact equality. In addition, the sorting uses $0$-based indices
  $\pi_0, \dots, \pi_{|\mathcal{J}|-1}$ while the sum starts at $j' = 1$.
- **Counterexample**:
  `Papers.arxiv_2409_12436.prop3_equality_condition_counterexample`
  (`Papers/arxiv_2409_12436/Errata.lean`).
  With `u = (0, 2, 1)`, `r = (0, 10, 6)`, and `xbar = (1, 3/5, 1/4) ∈ caopRelaxSpace 2`, the
  capacities are `β = (2/5, 3/5, 1/4)` (total `5/4 ≥ 1`). In descending reward order
  `π = (some 0, some 1, none)`, the $0$-based prefix sums are `3/5`, `17/20`, `5/4` and the
  $1$-based partial sums are `0`, `1/4`, `13/20`; none equals $1$.
- **Formalization**: Replace the inclusive equality by an inequality on $0$-based `Fin n`
  (`IsCriticalIndex`):
  $$\sum_{t < k^*} \bar{\beta}_{i\pi_t} < 1 \le \sum_{t \le k^*} \bar{\beta}_{i\pi_t}.$$
  With this condition, `existsUnique_isCriticalIndex` proves existence and uniqueness whenever
  $\sum_j \bar{\beta}_{ij} \ge 1$, and `prop3_ndsp_optimal` / `prop3_strong_duality`
  (`Papers/arxiv_2409_12436/BendersFractional.lean`) prove that
  $\bar{\lambda}'_i = r_{i\pi_{k^*}}$ and $\bar{\eta}_{ij} = [r_{ij} - r_{i\pi_{k^*}}]_+$ are
  optimal for $[\mathbf{nDSP}_i]$ with zero duality gap (even under weak antitone reward
  orderings). On the counterexample instance, $k^* = 2$ (`none`) gives exact optimal value `15/2`.

---

### 2. Proposition 4, Eq. `(33)` / `(A.17)`: Un-transposed Index in Cut Coefficient

- **Source location**: Section 3.2.2, Proposition 4 (Eq. `(33)`, lines 542–546) and Appendix A.1.4, Eq. `(A.17)` (lines 1720–1722) of
  `arXiv:2409.12436`.
- **Published statement**: In expanding Eq. `(A.16)`,
  $$\bar{\lambda}'_i + \sum_{j \in \mathcal{J}} \bar{\nu}'_{ij} x_j + \sum_{j \in \mathcal{J}} \sum_{k \in \mathcal{J}} \bar{\mu}'_{ijk} (1 - \delta_{ijk} x_k),$$
  Eqs. `(33)` and `(A.17)` collect the coefficient of $x_j$ as
  $$\theta_i \le \bar{\lambda}'_i + \sum_{j \in \mathcal{J}} \sum_{k \in \mathcal{J}} \bar{\mu}'_{ijk} + \sum_{j \in \mathcal{J}} \left(\bar{\nu}'_{ij} - \sum_{k \in \mathcal{J}} \delta_{ijk} \bar{\mu}'_{ijk}\right) x_j.$$
- **Note**: In Eq. `(A.16)`, $\delta_{ijk} \bar{\mu}'_{ijk}$ multiplies $x_k$, not $x_j$.
  Swapping the summation indices $(j, k)$ to collect the coefficient of $x_j$ yields
  $-\sum_{k \in \mathcal{J}} \delta_{ikj} \bar{\mu}'_{ikj}$, not
  $-\sum_{k \in \mathcal{J}} \delta_{ijk} \bar{\mu}'_{ijk}$. Leaving the indices un-transposed
  produces an invalid Benders cut that can cut off optimal feasible integer decisions in $\Omega$
  and fails tightness at $\bar{\bs{x}}$, even when there are no ties and prefix-sum equality holds
  exactly.
- **Counterexample**:
  `Papers.arxiv_2409_12436.prop4_index_swap_invalid_cut_counterexample`
  (`Papers/arxiv_2409_12436/Errata.lean`).
  With `u = (0, 1, 2)`, `r = (0, 10, 1)`, and `xbar = (1, 4/5, 3/5) ∈ caopRelaxSpace 2`, the
  capacities are `β = (1/5, 2/5, 3/5)`, so `k* = 1` (`some 1`) satisfies exact prefix-sum equality
  `2/5 + 3/5 = 1`, `λ' = 1`, `η = (0, 9, 0)`, and there is no tie at `some 0` (`2/5 ≠ 4/5`).
  The literal cut Eq. `(33)` (`prop4LiteralCut`) simplifies to `10 - 9 x_{some 0}`, which
  evaluates to `1 < 10 = spOptVal u r x*` at the optimal integer assortment
  `x* = caopIndicatorVec {0} ∈ caopDecisionSpace 2` (cutting off `x*`) and evaluates to
  `14/5 ≠ 23/5 = nspOptVal u r xbar` at `xbar`.
- **Formalization**: Transpose $(j, k) \mapsto (k, j)$ in the coefficient of $x_j$:
  $$\theta_i \le \bar{\lambda}'_i + \sum_{j \in \mathcal{J}} \sum_{k \in \mathcal{J}} \bar{\mu}'_{ijk} + \sum_{j \in \mathcal{J}} \left(\bar{\nu}'_{ij} - \sum_{k \in \mathcal{J}} \delta_{ikj} \bar{\mu}'_{ikj}\right) x_j$$
  (`fractionalBendersCut` and `fractionalBendersCut_eq_expanded` in
  `Papers/arxiv_2409_12436/BendersFractional.lean`). On the counterexample instance, this gives
  `10 - 9 x_{some 1}`, which equals `23/5` at `xbar` and `10` at `x*`.

---

### 3. Proposition 4, Eqs. `(31)`–`(32)` & `(A.14)`: Double-Counting at Ties

- **Source location**: Section 3.2.2, Proposition 4 (Eqs. `(31)`–`(32)`,
  lines 530–540) and Appendix A.1.4, Eq. `(A.14)` (line 1718) of `arXiv:2409.12436`.
- **Published statement**:
  $$\bar{\nu}'_{ij} = \bar{\eta}_{ij} \cdot \mathbb{I}\{\bar{\beta}_{ij} = \bar{x}_j\}, \qquad
    \bar{\mu}'_{ijk} = \bar{\eta}_{ij} \cdot \mathbb{I}\{\bar{\beta}_{ij} = 1 - \delta_{ijk}\bar{x}_k,\; k = k^*_{ij}\},$$
  and Eq. `(A.14)` replaces $\bar{\beta}_{ij}$ by the sum of both indicator terms.
- **Note**: Whenever both arguments of the minimum defining $\bar{\beta}_{ij}$ tie, i.e.,
  $\bar{\beta}_{ij} = \bar{x}_j = 1 - \delta_{ijk^*_{ij}} \bar{x}_{k^*_{ij}}$ with
  $\bar{\eta}_{ij} > 0$, both indicators equal $1$ simultaneously. Consequently both
  $\bar{\nu}'_{ij}$ and $\bar{\mu}'_{ijk^*_{ij}}$ are assigned $\bar{\eta}_{ij}$, double-counting
  $\bar{\eta}_{ij} \bar{\beta}_{ij}$ in Eq. `(A.14)` and breaking equality with Eq. `(A.13)`
  (and hence breaking cut tightness at $\bar{\bs{x}}$ even after fixing the index transposition).
- **Counterexample**:
  `Papers.arxiv_2409_12436.prop4_tie_double_counting_counterexample`
  (`Papers/arxiv_2409_12436/Errata.lean`).
  With `u = (0, 1, 2)`, `r = (0, 10, 1)`, and `xbar = (1, 1/2, 1/2) ∈ caopRelaxSpace 2`, at
  `some 0` we have `β_{some 0} = 1/2 = xbar_{some 0} = 1 - xbar_{some 1}` with unique argmin
  `some 1` and exact prefix-sum equality `1/2 + 1/2 = 1`. Both `prop4LiteralNuPrime` and
  `prop4LiteralMuPrime` equal `9`, so even the index-corrected Eq. `(A.16)` expression evaluates
  at `xbar` to `1 + 9*(1/2) + 9*(1/2) = 10 ≠ 11/2 = nspOptVal u r xbar`.
- **Formalization**: Enforce mutual exclusion between the two branches—for example, assign
  $\bar{\mu}'_{ijk} = \bar{\eta}_{ij}$ only when $\bar{\beta}_{ij} \ne \bar{x}_j$ and
  $k = k^*_{ij}$ (`prop4NuPrime` and `prop4MuPrime` in
  `Papers/arxiv_2409_12436/BendersFractional.lean`). Under this definition, every $j$ selects
  exactly one active linear upper bound of $\beta_{ij}(x)$ that is tight at $\bar{\bs{x}}$,
  restoring validity and tightness (`prop4_fractionalBendersCut_valid_and_tight`; value `11/2`
  at `xbar` on the counterexample instance).

---

### 4. Proposition 4: Relaxation vs. Equivalence with Cut `(30)`

- **Source location**: Section 3.2.2, Proposition 4 (lines 542–545) and
  Appendix A.1.4 (Eqs. `(A.13)`–`(A.17)`, lines 1716–1723) of `arXiv:2409.12436`.
- **Published statement**: "Then Cut `(30)` is equivalent to [Cut `(33)`]", with Eqs. `(A.13)`–`(A.17)` written as a chain of equalities from
  $\bar{\lambda}'_i + \sum_j \bar{\eta}_{ij} \bar{\beta}_{ij}$ to the linear cut in $\bs{x}$.
- **Note**: In Cut `(30)`, $\beta_{ij}(\bs{x}) = \min\{x_j, \min_k (1 - \delta_{ijk} x_k)\}$
  is a pointwise minimum of affine functions of $\bs{x}$. Replacing $\beta_{ij}(\bs{x})$ by the
  single branch active at $\bar{\bs{x}}$ gives a concave upper linearization (a supergradient
  upper bound at $\bar{\bs{x}}$) that satisfies
  $$\bar{\lambda}'_i + \sum_{j \in \mathcal{J}} \bar{\eta}_{ij} \beta_{ij}(\bs{x}) \le
    \bar{\lambda}'_i + \sum_{j, k \in \mathcal{J}} \bar{\mu}'_{ijk} +
    \sum_{j \in \mathcal{J}} \left(\bar{\nu}'_{ij} - \sum_{k \in \mathcal{J}} \delta_{ikj} \bar{\mu}'_{ikj}\right) x_j$$
  for all $\bs{x}$, with equality at $\bs{x} = \bar{\bs{x}}$, but the inequality can be strict at
  other $\bs{x} \in \Omega$. Therefore, even after repairing Items 2 and 3, Cut `(30)` strictly
  implies the repaired linear Cut `(33)` rather than being equivalent to it.
- **Counterexample**:
  `Papers.arxiv_2409_12436.prop4_non_equivalence_counterexample`
  (`Papers/arxiv_2409_12436/Errata.lean`).
  On the tie-free 3-option `[CAOP]` instance from Item 2 (`xbar = (1, 4/5, 3/5)`), at the
  feasible empty assortment `xEmpty = caopIndicatorVec ∅ ∈ caopDecisionSpace 2`, Cut `(30)`
  evaluates to `betaBendersCut = 1` whereas the repaired linear Cut `(33)` evaluates to
  `fractionalBendersCut = 10`. Thus `(xEmpty, θ = 5)` satisfies the repaired linear Cut `(33)`
  (`5 ≤ 10`) while violating Cut `(30)` (`5 > 1`).
- **Formalization**: State Proposition 4 as a valid tight affine relaxation of Cut `(30)`: the repaired
  linear Cut `(33)` dominates Cut `(30)` globally
  (`ndspObj_nspBeta_le_fractionalBendersCut`), coincides with Cut `(30)` and $[\mathbf{nSP}_i]$ at
  $\bar{\bs{x}}$ (`fractionalBendersCut_eq_ndspObj_at_xbar`), and therefore gives a valid, tight
  Benders optimality cut for both $[\mathbf{nSP}_i]$ and $[\mathbf{SP}_i]$
  (`prop4_fractionalBendersCut_valid_and_tight`, `isBendersCut_fractionalBendersCut`,
  `IsMPFeasible.theta_le_fractionalBendersCut` in
  `Papers/arxiv_2409_12436/BendersFractional.lean`).

## Source & Attribution

- **Title**: *Approximate Resolution of Stochastic Choice-based Discrete Planning*
- **Author(s)**: Jiajie Zhang, Yun Hui Lin, Gerardo Berbeglia
- **Copyright**: Copyright © 2024 Jiajie Zhang, Yun Hui Lin, Gerardo Berbeglia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.12436 (`arXiv:2409.12436v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: This formalization covers all compiled mathematical definitions,
  constructions, reductions, numbered propositions (Propositions 1–4), Appendix A.1 proofs,
  Section 3.2.3–3.2.4 algorithmic properties, Section 4 sample average approximation (SAA)
  convergence and gap-estimation theory, and Section 6 cooperative-scenario redundancy results in
  `Manuscript.tex`.
- **Empirical sections**: Section 5 (computational experiments on synthetic/benchmark datasets),
  Table 10 in Section 6, and Appendices A.2–A.3 report empirical solver benchmarks and numerical
  tables rather than mathematical theorems, and are therefore outside the scope of formal proof.
- **Formalization notes**: Four statement discrepancies in Section 3.2.2 (Propositions 3 and 4) and
  Appendix A.1.3–A.1.4 were identified during formalization; compiling counterexamples on genuine
  3-option `[CAOP]` instances and sharp amended theorems are provided in `Errata.lean` and
  `BendersFractional.lean` and documented in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2409_12436` across the eight modules below:

| Module | Paper Sections & Results | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sec. 2.1 (`[DPP]`, Eqs. `(1)`–`(4)`) | `polyhedralBinarySet`, `polyhedralRelaxSet`, `offerSet`, `IsUtilityMaximizer`, `IsUniqueUtilityMaximizer`, `chosenOption`, `choiceIndicator`, `scenarioRevenue`, `integrable_scenarioRevenue`, `dppObjective`, `dppOptVal`, `exists_dppOptVal_attained`, `dppObjective_eq_integral_unique` |
| `Applications.lean` | Sec. 2.2–2.5 (`[CAOP]`, `[FLoP]`, `[MSMFLP]`, Eqs. `(5)`–`(10)`) | `caopDecisionSpace`, `caopOptVal_eq_dppOptVal`, `flopDecisionSpace`, `flopReward_lt_iff_flopUtility_gt`, `flopOptVal_eq_dppOptVal`, `msmflpDecisionSpace`, `huffUtility`, `msmflpReward`, `msmflpReward_mono`, `msmflpOptVal_eq_dppOptVal` |
| `Formulation.lean` | Sec. 3.1 (`[ADPP]` MILP, Eqs. `(11)`–`(15f)`) | `IsADPPFeasible`, `adppObj`, `adppOptVal`, `adppObj_eq_saaIndexedObjective`, `isADPPFeasible_unique_y_of_injOn`, `adppOptVal_eq_saaMax_of_injOn`, `exists_binary_adpp_attaining_max_reward`, `exists_adppOptVal_attained` |
| `BendersInteger.lean` | Sec. 3.2, 3.2.1 & App. A.1.1 (`[MP]`, `[SP_i]`, `[DSP_i]`, Prop. 1, Cut `(21)`) | `IsSPFeasible`, `spOptVal`, `IsMPFeasible`, `mpOptVal_eq_adppOptVal`, `IsDSPFeasible`, `dspObj`, `dspOptVal`, `spObj_le_dspObj`, `prop1Lam`, `prop1Mu`, `prop1Nu`, `prop1_dsp_optimal`, `integerBendersCut`, `integerBendersCut_valid_and_tight`, `isBendersCut_integerBendersCut` |
| `BendersFractional.lean` | Sec. 3.2.2 & App. A.1.2–A.1.4 (`[nSP_i]`, `[nDSP_i]`, Prop. 2, repaired Prop. 3, Cut `(30)`, repaired Prop. 4) | `rankParam`, `nspBeta`, `IsNSPFeasible`, `nspOptVal_eq_neg_boxMinCost`, `prop2_isNSPFeasible_iff_isSPFeasible`, `prop2_nspOptVal_eq_spOptVal`, `IsNDSPFeasible`, `IsCriticalIndex`, `existsUnique_isCriticalIndex`, `prop3_ndsp_optimal`, `prop3_strong_duality`, `betaBendersCut`, `fractionalBendersCut`, `prop4_fractionalBendersCut_valid_and_tight`, `isBendersCut_fractionalBendersCut` |
| `HeuristicAndInsight.lean` | Sec. 3.2.3 (greedy rounding), Sec. 3.2.4 (stabilization, Eqs. `(34)`–`(35)`), Sec. 6 (cooperative scenarios & `[SAFLP]`, Eqs. `(48)`–`(51b)`) | `caopGreedyRound_mem_caopDecisionSpace`, `flopGreedyRound_mem_flopDecisionSpace`, `msmflpGreedyRound_mem_msmflpDecisionSpace`, `stabilizeIterate_mem_polyhedralRelaxSet`, `updateStabilizer_mem_convexHull`, `stage1_stopping_criterion_bound`, `IsCooperativeScenario`, `cooperativeScenarios`, `isCooperativeScenario_iff_spOptVal_eq_saflpSpOptVal`, `reducedADPPOptVal_eq_adppOptVal`, `msmflp_cooperativeScenarios_eq_univ`, `msmflp_adppOptVal_eq_saflpOptVal` |
| `GapEstimation.lean` | Sec. 4 (SAA convergence, bias, monotonicity, gap estimators, Eqs. `(36)`–`(43)`) | `saaEmpObj`, `saaMaxVal_eq_neg_saaOptimalValue`, `kleywegt_saaOptSet_subset_exp_bound`, `tendsto_prob_saaOptSet_subset`, `dppOptVal_le_integral_saaMaxVal`, `repMean`, `integral_repMean_eq`, `integral_saaMaxVal_succ_le_of_iid`, `repMeanVar`, `integral_repMeanVar_eq_variance_div`, `exactLowerBound_le_dppOptVal`, `validationMean`, `bestValidationVal`, `relOptGap`, `relOptGapUpper`, `integral_relOptGap_nonneg_of_indep` |
| `Errata.lean` | Sec. 3.2.2 & App. A.1.3–A.1.4 counterexamples | `prop3_equality_condition_counterexample`, `prop4_index_swap_invalid_cut_counterexample`, `prop4_tie_double_counting_counterexample`, `prop4_non_equivalence_counterexample` |

## Upstream Carriers Reused

The formalization is built on canonical shared carriers across `Mathlib` and `PaperLib`:

- Binary and unit-interval decision vectors: `Optimization.IsBinary`, `Optimization.IsBinaryVec`,
  `Optimization.IsUnitIntervalVec` (`PaperLib.Optimization.IntegerProgramming.BlockFixing`).
- Benders optimality cuts: `Optimization.IsBendersCut` (`PaperLib.Optimization.Benders.Basic`).
- Box-constrained linear knapsack duality: `Optimization.IsBoxSumFeasible`,
  `Optimization.boxMinLine`, `Optimization.boxMinCost`
  (`PaperLib.Optimization.PiecewiseLinear.BoxMinCost`).
- Sample average approximation and empirical statistics: `ProbabilityTheory.saaIndexedObjective`,
  `ProbabilityTheory.saaOptimalValue`, `ProbabilityTheory.sampleMean`,
  `ProbabilityTheory.unbiasedSampleVariance`, `ProbabilityTheory.stdNormalUpperQuantile`, and
  Mathlib sub-Gaussian concentration (`ProbabilityTheory.HasSubgaussianMGF`).
