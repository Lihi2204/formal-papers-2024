# Formalization of arXiv:2403.03686v1 — *A Methodology for the Cross-Dock Door Platforms Design Under Uncertainty*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Laureano F. Escudero, M. Araceli Garín, and Aitziber Unzueta, *A methodology for the Cross-dock Door Platforms design under uncertainty* ([arXiv:2403.03686v1](https://arxiv.org/abs/2403.03686), `arXiv:2403.03686v1`)
- **Umbrella module**: `Papers/arxiv_2403_03686.lean` (`Papers.arxiv_2403_03686`)
- **Dependencies**: `Mathlib`, `TauCeti`, `PaperLib.Optimization.IntegerProgramming.MultipleChoiceRLT`, and `PaperLib.Optimization.StochasticProgramming.ClusterRelaxation`
- **Axioms**: Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`, zero external megatheorems, zero open-conjecture hypotheses
- **Build**: `lake build`

## Formalization Notes

See [Formalization Notes](#formalization-notes) for minor statement and table discrepancies in `arXiv:2403.03686v1` (Step 2 remainder cluster cardinality when $\kappa_{c1} \mid |\Omega^{c1}|$, door cover budgets and cluster-supported Step 3 pruning in `\eqref{z_1}`–`\eqref{z-c}`, Step 4 outsourcing sum vs. scenario count and capacity-level step schedules, BSC homogenization scenario index $\omega \in \Omega_b$ vs. $\omega \in \Omega \setminus \Omega_b$, and Table 2 row `I7` `#nz` / `#m_c` entries) together with compiling Lean counterexamples and explicit standing domain hypotheses.

- **Paper**: Laureano F. Escudero, M. Araceli Garín, and Aitziber Unzueta, *A methodology for the Cross-dock Door Platforms design under uncertainty*, `arXiv:2403.03686v1` (`CDDP-TS.tex`, posted 2024-03-06, https://arxiv.org/abs/2403.03686)

All items below refer to the compiled `arXiv:2403.03686v1` manuscript (`CDDP-TS.tex`). Each statement discrepancy is accompanied by a compiling Lean 4 counterexample on concrete `CrossDockProblem` instances satisfying all standing assumptions of the paper, together with the corresponding sharp formalized statement.

---

### 1. Section 4.1, Step 2 (`CDDP-TS.tex`, line 454): Remainder Subcluster Cardinality in Two-Step Clustering

- **Source statement (`arXiv:2403.03686v1`, Section 4.1 `\label{sec:cluster-gen}`, Step 2, lines 452–455)**:
  For a non-singleton Step-1 cluster $|\Omega^{c1}| > 1$ and maximum subcluster size $\kappa_{c1}$, Step 2 partitions $\Omega^{c1}$ into subclusters $\Omega_{c1}^{c2}$ with $|\Omega_{c1}^{c2}| \le \kappa_{c1}$ and writes:
  > *"As a matter of fact, $|\Omega_{c1}^{c2}| = \kappa_{c1}$, for all clusters $c2$ but cluster $\ell$, where $|\Omega_{c1}^\ell| < \kappa_{c1}$, such that $\Omega_{c1}^\ell = \Omega^{c1} \setminus \bigcup_{c2 \in \mathcal{C}_{c1}^2 : c2 \neq \ell} \Omega_{c1}^{c2}$."*
- **Note**:
  When $\kappa_{c1}$ divides $|\Omega^{c1}|$ (for example $|\Omega^{c1}| = 2, \kappa_{c1} = 2$, or $|\Omega^{c1}| = 5, \kappa_{c1} = 1$ as in Table 2 row `I4`), every nonempty partition block whose remaining blocks all have size $\kappa_{c1}$ must satisfy $|\Omega_{c1}^\ell| = \kappa_{c1}$ rather than $|\Omega_{c1}^\ell| < \kappa_{c1}$ (the phrase *"if any"* for this divisibility case is omitted in the printed sentence).
- **Lean counterexample & sharp statement (`Papers/arxiv_2403_03686/ClusterDecomposition.lean`)**:
  - Counterexample: `Papers.arxiv_2403_03686.erratum_step2_remainder_strict_lt_when_dvd` (`|\Omega^{c1}| = 2` on `twoDoorExampleProblem` with $\kappa = 2$).
  - Amended statement: `Papers.arxiv_2403_03686.exists_twoStep_cluster_partition` proves `(clusters ℓ).card < κ p ↔ ¬ κ p ∣ (step1Clusters M N p).card`.

---

### 2. Section 4.3 & Section 5, Step 3 (`CDDP-TS.tex`, lines 555–566, 604–617): Door Cover Budgets and Cluster-Supported Pruning

- **Source statements (`arXiv:2403.03686v1`, Section 4.3 `\label{sec:lazy}`, lines 555–566, and Section 5 `\label{sec:SCS4B}`, Step 3, `\eqref{z_1}`–`\eqref{z-c}`, lines 604–617)**:
  1. Section 4.3 completes a first-stage feasible design $(\alpha, \beta)$ by setting $\hat{\alpha}_{0i} = 1$ on all unbuilt strip doors $i \in \mathcal{I}$ and $\hat{\beta}_{0j} = 1$ on all unbuilt stack doors $j \in \mathcal{J}$ so that $\sum_k \hat{\alpha}_{ki} = 1$ for every $i \in \mathcal{I}$ and $\sum_k \hat{\beta}_{kj} = 1$ for every $j \in \mathcal{J}$, noting constraints `(2a)–(2f)`.
  2. Section 5 Step 3 fixes $(\alpha, \beta)$ on cluster $c$ (adding basic capacities on $\{i \in \mathcal{I}^c : k(i) = 0\}$ and $\{j \in \mathcal{J}^c : k(j) = 0\}$), solves the $|\Omega|$ scenario submodels `\eqref{h-omega}`, defines used active-door sets $\hat{\mathcal{I}}^c = \{i \in \mathcal{I}^c : \exists m \in \mathcal{M}^\omega, \omega \in \Omega, \hat{x}_{mi} = 1\}$ and $\hat{\mathcal{J}}^c \subseteq \mathcal{J}^c$, and evaluates the feasible upper bound $z^c = z_1^c + \sum_{\omega \in \Omega} w^\omega z_2^\omega$ with $z_1^c = \sum_{i \in \hat{\mathcal{I}}^c} F_{k(i)i} \hat{\alpha}_{k(i)i} + \sum_{j \in \hat{\mathcal{J}}^c} F_{k(j)j} \hat{\beta}_{k(j)j}$.
- **Discrepancies**:
  1. **Door cover bounds `\eqref{Q2}`, `\eqref{Q5}`**: Completing basic capacities across all candidate doors gives $\sum_{i \in \mathcal{I}} \sum_{k \in \mathcal{K}_i} \hat{\alpha}_{ki} = |\mathcal{I}|$, which satisfies `(2b)` if and only if $|\mathcal{I}| \le \overline{I}$ (and $|\mathcal{J}| \le \overline{J}$ for `(2e)`). Likewise, the Step 3 pruned design installing only used doors satisfies `(2b)` and `(2e)` if and only if $|\hat{\mathcal{I}}^c| \le \overline{I}$ and $|\hat{\mathcal{J}}^c| \le \overline{J}$ (both hold automatically in the Section 6.1 testbed, where $\overline{I} = |\mathcal{I}| + 1$ and $\overline{J} = |\mathcal{J}| + 1$).
  2. **Cluster-door support in `\eqref{h-omega}` vs. `\eqref{z_1}`**: Because `\eqref{z_1}` sums installation costs only over $\hat{\mathcal{I}}^c \subseteq \mathcal{I}^c$ and $\hat{\mathcal{J}}^c \subseteq \mathcal{J}^c$, leaving positive basic capacities $S_{0i}, R_{0j}$ enabled on doors outside $\mathcal{I}^c, \mathcal{J}^c$ in `\eqref{h-omega}` (as written in Section 4.3) allows scenario $\omega$-submodels for $\omega \notin \Omega^c$ to route positive flow through doors $i \in \mathcal{I} \setminus \mathcal{I}^c$ whose installation costs $F_{0i}$ are omitted from $z_1^c$, causing $z^c < z^*$ (`clusterPrunedTotalCost < cddpOptVal`). Restricting Step 3 capacity fixing to $\mathcal{I}^c$ and $\mathcal{J}^c$ (`clusterCompletedDesign Ic Jc`) under positive node volumes `0 < inVolume ω m`, `0 < outVolume ω n` confines all used doors to $\mathcal{I}^c, \mathcal{J}^c$, making `clusterPrunedTotalCost` agree with the global `CDDP-TS` objective and restoring $z^* \le z^c$.
- **Lean counterexamples & sharp statements (`Papers/arxiv_2403_03686/ScenarioSubmodel.lean`, `Matheuristic.lean`)**:
  - Counterexamples: `Papers.arxiv_2403_03686.erratum_completedDesign_violates_cover_when_iBar_lt_card` (`ScenarioSubmodel.lean`) and `Papers.arxiv_2403_03686.erratum_clusterPrunedInfraCost_lt_prunedInfraCost` (`Matheuristic.lean`, exhibiting $z^c \le 61 < 500 \le z^*$).
  - Amended statements: `CrossDockProblem.isFirstStageFeasible_designOfLevels_iff`, `CrossDockProblem.isCDDPFeasible_prunedDecision`, `CrossDockProblem.cddpOptVal_le_prunedTotalCost`, `CrossDockProblem.isCDDPFeasible_prunedDecision_of_clusterCompletedDesign`, and `CrossDockProblem.cddpOptVal_le_clusterPrunedTotalCost`.

---

### 3. Section 5, Step 4 (`CDDP-TS.tex`, lines 673, 685–686, 703, 707): Outsourcing Metric $out$ and Capacity-Level Step Size

- **Source statements (`arXiv:2403.03686v1`, Algorithm 1 `\label{alg}`, Step 4, lines 673, 685–686, and notation list, lines 703, 707)**:
  1. Line 673 defines $out = \sum_{\omega \in \Omega} (\hat{\alpha}_0^\omega + \hat{\beta}_0^\omega)$ and tests $out \le \rho |\Omega|$, whereas line 703 defines $out$ in prose as the *"number of scenarios with 'outsourcing' in set $\Omega$, i.e. the solutions that have either $\hat{\alpha}_0^\omega = 1$ or $\hat{\beta}_0^\omega = 1$"*.
  2. Lines 685–686 update positive non-maximal door capacity levels via $k(i) := \min\{k(i) + \delta \cdot |\mathcal{K}_i|, |\mathcal{K}_i|\}$ and $k(j) := \min\{k(j) + \delta \cdot |\mathcal{K}_j|, |\mathcal{K}_j|\}$, whereas line 707 defines $\delta \ge 1$ as the integer *"number of capacity levels to increase the current capacity one"* (under $\delta \ge 1$, multiplying by $|\mathcal{K}_i|$ jumps immediately to $|\mathcal{K}_i|$ in one step).
- **Note**:
  When a scenario $\omega$ activates both strip and stack outsourcing ($\hat{\alpha}_0^\omega = \hat{\beta}_0^\omega = 1$), $\hat{\alpha}_0^\omega + \hat{\beta}_0^\omega = 2$ contributes $2$ to line 673's sum vs. $1$ to line 703's scenario count, so at $\rho = 1$ (`allOutsourcingDecision`) the prose count satisfies $2 \le 1 \cdot |\Omega|$ while line 673's sum yields $4 > 1 \cdot |\Omega|$. At zero tolerance $\rho = 0$ (no outsourcing), the two criteria are equivalent.
- **Lean counterexample & sharp statements (`Papers/arxiv_2403_03686/Matheuristic.lean`)**:
  - Counterexample: `Papers.arxiv_2403_03686.erratum_outsourcingSum_ne_outsourcingScenarioCount`.
  - Repaired / generalized statements: both `outsourcingSum` and `outsourcingScenarioCount` are formalized along with the sharp two-sided bound `outsourcingScenarioCount_le_outsourcingSum` / `outsourcingSum_le_two_mul_outsourcingScenarioCount` and exact $\rho = 0$ equivalence `outsourcingSum_eq_zero_iff_scenarioCount_eq_zero` / `CrossDockProblem.isAcceptableOutsourcing_zero_iff_not_isOutsourcingDecision`. Capacity-level increments `incrementClusterStripLevel` and `incrementClusterStackLevel` are parameterized by an arbitrary step schedule `step : I → ℕ` (`1 ≤ step i`), encompassing both additive steps $\delta$ and scaled steps $\delta |\mathcal{K}_i|$.

---

### 4. Section 6.1 (`CDDP-TS.tex`, line 768): Scenario Set Index in BSC Disruption Homogenization

- **Source statement (`arXiv:2403.03686v1`, Section 6.1 `\label{sec:testbed-gen}`, lines 767–768)**:
  When merging Basic Scenario Clusters $b \in \mathcal{B}$ with inherited door sets $\mathcal{I}_b \subseteq \mathcal{I}, \mathcal{J}_b \subseteq \mathcal{J}$ and scenario sets $\Omega_b \subseteq \Omega$:
  > *"The door capacity disruption fractions are fixed as follows for homogenisation purposes: $D_i^\omega = 1$, for $i \in \mathcal{I} \setminus \mathcal{I}_b$ (respectively, $D_j^\omega = 1$, for $j \in \mathcal{J} \setminus \mathcal{J}_b$), for $\omega \in \Omega \setminus \Omega_b, b \in \mathcal{B}$."*
- **Note**:
  Quantifying over the complement $\omega \in \Omega \setminus \Omega_b$ disables doors outside $\mathcal{I}_b$ in every scenario *not* belonging to BSC $b$ (for instance, when merging a smaller BSC $\mathcal{I}_0 \subsetneq \mathcal{I}_1 = \mathcal{I}$ with a larger BSC, $b = 0$ forces $D_i^\omega = 1$ on $\mathcal{I}_1 \setminus \mathcal{I}_0$ inside $\Omega_1$, while $b = 1$ has $\mathcal{I} \setminus \mathcal{I}_1 = \emptyset$ and leaves $\Omega_0$ unconstrained; on benchmark instance `I3` $= 8 \times 4S \cup 10 \times 5S$, this produces `#nc = 24020` instead of Table 2's `26000`). Fixing $D_i^\omega = 1$ on $i \in \mathcal{I} \setminus \mathcal{I}_b$ and $D_j^\omega = 1$ on $j \in \mathcal{J} \setminus \mathcal{J}_b$ for $\omega \in \Omega_b$ (`b = bscOf ω`) restricts each scenario in $\Omega_b$ to its own inherited doors $\mathcal{I}_b, \mathcal{J}_b$ and reproduces the merged dimension counts in Table 2.
- **Lean counterexample & sharp statements (`Papers/arxiv_2403_03686/TestbedDimensions.lean`)**:
  - Counterexample: `Papers.arxiv_2403_03686.erratum_bscHomogenization_complement_disables_doors`.
  - Amended statements: `CrossDockProblem.IsBSCHomogenized`, `CrossDockProblem.eligStrip_subset_of_isBSCHomogenized`, `CrossDockProblem.eligStack_subset_of_isBSCHomogenized`, and `CrossDockProblem.lipDimensions_eq_merged_of_isBSCHomogenized`.

---

### 5. Section 6.2, Table 2 (`CDDP-TS.tex`, line 853, Row `I7`): `#nz` Subtotal and Largest-Cluster `#m_c`

- **Source statement (`arXiv:2403.03686v1`, Section 6.2, Table 2 `\label{tb:2}`, line 853)**:
  Row `I7` ($8 \times 4S \cup 10 \times 5S \cup 15 \times 6S \cup 20 \times 10S$, $|\Omega| = 20, |\mathcal{I}| = |\mathcal{J}| = 10, |\mathcal{K}_i| = |\mathcal{K}_j| = 5, |\Omega^c| = 4$) reports `#nz = 725480` and `#m_c = 35662`.
- **Discrepancies**:
  1. **Full `#nz` (`725680` vs. `725480`)**: Summing the second-stage nonzero counts of the four constituent BSCs gives $(20360 - 80) + (43650 - 100) + (128670 - 120) + (533300 - 200) = 725480$, which omits the $2 \cdot (10 \cdot 5 + 10 \cdot 5) = 200$ first-stage clique/cover nonzeros of `\eqref{Q1}`–`\eqref{Q2}` and `\eqref{Q4}`–`\eqref{Q5}`. Including those `200` first-stage nonzeros yields `#nz = 725680` (matching the accounting used in all other rows `I1`–`I6` and `I8`, where row `I8` satisfies $200 + 3 \times 725480 = 2176640$).
  2. **Largest-cluster constraint count `#m_c` (`35622` vs. `35662`)**: A largest subcluster of `I7` has $|\Omega^c| = 4$ scenarios from $20 \times 10S$ with $|\mathcal{I}^c| = |\mathcal{J}^c| = 10$ (matching `#n01_c = 1868`, `#nc_c = 193600`, and `#z_c = 426680`, identical to row `I6` on line 852), whose constraint count is $(10 + 1 + 10 + 1) + 4 \cdot (10 + 40 + 10 + 40 + 400 \cdot 22) = 35622$ (as printed in row `I6`) rather than `35662`.
- **Lean verification (`Papers/arxiv_2403_03686/TestbedDimensions.lean`)**:
  - `Papers.arxiv_2403_03686.benchmarkLIPDimensions_mergedBSC`, `Papers.arxiv_2403_03686.benchmarkClusterDimensions`, and `Papers.arxiv_2403_03686.erratum_table2_row_I7_dimensions`.

---

### Standing Domain Assumptions Made Explicit in Lean

Because `CrossDockProblem` stores real-valued cost, capacity, weight, and disruption fields without bundling sign invariants into the carrier type, standard physical domain assumptions tacit in `CDDP-TS.tex` are stated as explicit hypotheses where needed:

- **Scenario probability weights (`CrossDockProblem.HasScenarioWeights`)**: $w^\omega \ge 0$ and $\sum_{\omega \in \Omega} w^\omega = 1$ (Section 2, lines 302–303).
- **Nonnegative door installation costs (`CrossDockProblem.HasNonnegInstallCosts`)**: $F_{ki} \ge 0$ and $F_{kj} \ge 0$ in `cdOption1LB_le_cddpOptVal`, `cdOption2LB_le_cddpOptVal`, and `cdBestLowerBound_le_cddpOptVal`; because `\eqref{c-model}`, `\eqref{strip-c-model}`, and `\eqref{stack-c-model}` sum first-stage installation costs only over active cluster doors $\mathcal{I}^c \subseteq \mathcal{I}$ and $\mathcal{J}^c \subseteq \mathcal{J}$, negative installation costs on inactive doors can violate $\underline{z} \le z^*$ (`Optimization.exists_negative_inactive_cost_clusterLB_gt_optVal`).
- **Nonnegative door-count budgets (`0 ≤ P.IBar`, `0 ≤ P.JBar`)**: required for nonemptiness of `cddpFeasibleSet` and `lipFeasibleSet` under `\eqref{Q2}` and `\eqref{Q5}`.
- **Nonnegative post-disruption net capacities (`CrossDockProblem.HasNonnegNetCapacities`)**: $(1 - D_i^\omega) S_{ki} \ge 0$ and $(1 - D_j^\omega) R_{kj} \ge 0$ (implicit from $D_i^\omega, D_j^\omega \in [0, 1]$ and $S_{ki}, R_{kj} \ge 0$ in Section 2) for nonemptiness and optimal attainment of the fixed-design scenario $\omega$-submodels `\eqref{h-omega}`.
- **Positive node pallet volumes (`0 < P.inVolume ω m`, `0 < P.outVolume ω n`)**: stated in `mem_eligStrip_of_raw_cap`, `mem_eligStack_of_raw_cap`, and `usedStripDoors_subset_of_clusterCompletedDesign` so zero-capacity doors cannot be assigned zero-volume nodes without violating capacity constraints.

## Source & Attribution

- **Title**: *A methodology for the Cross-dock Door Platforms design under uncertainty*
- **Authors / Creators**: Laureano F. Escudero (Universidad Rey Juan Carlos), M. Araceli Garín (Universidad del País Vasco, UPV/EHU), and Aitziber Unzueta (Universidad del País Vasco, UPV/EHU)
- **Source**: https://arxiv.org/abs/2403.03686 (`arXiv:2403.03686v1`, posted 2024-03-06)
- **Copyright**: Copyright © 2024 Laureano F. Escudero, M. Araceli Garín, and Aitziber Unzueta, retained under the license below
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source preprint is provided without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2403_03686/` (together with `Papers/arxiv_2403_03686.lean`, and `README.md`) are an AI-generated mathematical formalization adapted from the `arXiv:2403.03686v1` preprint
- **Non-Endorsement Notice**: Nothing in this formalization implies endorsement by the original authors or their institutions

## Scope & Overview

This directory formalizes the mathematical models, reformulations, scenario-cluster relaxations, primal heuristics, matheuristic invariants, optimality-gap certificates, and testbed dimension formulas of `arXiv:2403.03686v1` in Lean with standard axioms:

1. **Reusable Bilinear Linearization & Scenario-Cluster Infrastructure**:
   - **Sherali–Adams RLT1 & Guignard half-splitting (`PaperLib/Optimization/IntegerProgramming/MultipleChoiceRLT.lean`)**: multiple-choice simplex and binary selection vectors (`IsMultipleChoiceVec`, `IsBinaryMultipleChoiceVec`), outer-product matrices (`outerProdMatrix`), RLT1 coupling (`IsRLTCoupled`), exact binary product equivalence (`isRLTCoupled_iff_eq_outerProdMatrix`, `rltMultipleChoiceEquiv`), closed-form simplex vertex minimizers (`rowMinMatrix`, `colMinMatrix`), and Guignard symmetric half-split lower bounds (`guignard_halfSplit_le`).
   - **Two-stage scenario-cluster decomposition (`PaperLib/Optimization/StochasticProgramming/ClusterRelaxation.lean`)**: finite probability weights (`IsProbWeights`), cluster disjoint covers and partitions (`IsScenarioDisjointCover`, `IsScenarioPartition`, `fiberClusters`), two-step invariant-fiber and bounded-cardinality chunk clustering (`exists_bounded_card_chunk_partition`, `exists_twoStep_bounded_scenario_partition`), conditional weight disintegration (`clusterWeight`, `condScenarioWeight`), nonanticipativity relaxation lower bounds with subset-restricted nonnegative first-stage costs (`scenarioCluster_sInf_lb_le_twoStageRecourse_sInf_of_subsetCost`), partition-refinement monotonicity (`scenarioCluster_sInf_refinement_le`), and fixed-first-stage scenario separability (`isMinOn_twoStageRecourseObj_fixed_of_forall_isMinOn`, `twoStageRecourse_sInf_fixed_eq`).

2. **Two-Stage Stochastic Binary Quadratic Model `CDDP-TS` (`Model.lean`, Section 2)**:
   - Formalizes `CrossDockProblem` with candidate strip/stack doors $\mathcal{I}, \mathcal{J}$, door-dependent capacity-level sets $\mathcal{K}_i, \mathcal{K}_j$ (including basic capacities $S_{0i}, R_{0j}$), scenarios $\Omega$, scenario-dependent origin/destination sets $\mathcal{M}^\omega, \mathcal{N}^\omega$, pallet flows $H_{mn}^\omega$, disruption fractions $D_i^\omega, D_j^\omega$, preprocessed eligible door subsets $\mathcal{I}_m^\omega, \mathcal{J}_n^\omega$ (`eligStrip`, `eligStack`) augmented by outsourcing doors `none` (`eligStripAug`, `eligStackAug`), quadratic objective `\eqref{CDDP-obj}` (`cddpObj`), and generalized-assignment/capacity constraints `\eqref{CDDP-cons}` (`IsCDDPFeasible`).
   - Proves exactness of capacity preprocessing (`mem_eligStrip_of_raw_cap`, `mem_eligStack_of_raw_cap`), equivalence between non-outsourcing ($\alpha_0^\omega = \beta_0^\omega = 0$) and full assignment to physical doors, unconditional feasibility via `allOutsourcingDecision`, finiteness of the feasible set, and attainment of the optimal value $z^*$ (`exists_cddp_optimal`).

3. **Linearized MILP Reformulation `LIP` and LP Relaxation (`Linearization.lean`, Section 3 & Section 6.2)**:
   - Formalizes `LIPDecision` and RLT1 constraints `\eqref{LIP2}`–`\eqref{LIP4}` (`IsScenarioRLTFeasible`, `IsLIPFeasible`), proving pointwise product exactness $v_{minj}^\omega = x_{mi}^\omega y_{nj}^\omega$, bijection between `CDDP-TS` and `LIP` feasible sets (`cddpFeasibleEquivLIPFeasible`), equality of optimal values $z^*_{\text{LIP}} = z^*_{\text{CDDP-TS}}$ (`lipOptVal_eq_cddpOptVal`), continuous LP relaxation lower bound $z_{LP} \le z^*$ (`lipLPOptVal_le_cddpOptVal`), and exact uniform variable/constraint counts.

4. **Scenario Cluster Generation and Option 1 & Option 2 Lower Bounds (`ClusterDecomposition.lean`, `StripStackRelaxation.lean`, Sections 4.1, 4.2, 6.3)**:
   - Formalizes two-step scenario clustering by $(|\mathcal{M}^\omega|, |\mathcal{N}^\omega|)$ and bounded chunk size $\kappa_{c1}$ (`step1Clusters`, `exists_twoStep_cluster_partition`).
   - Formalizes active cluster door subsets $\mathcal{I}^c, \mathcal{J}^c$, cluster/conditional weights $w^c, w'^\omega$, the Option 1 CD $c$-submodel `\eqref{c-model}`, attainment of $\underline{z}^c$, refinement monotonicity, grand-cluster exactness, and the weighted lower bound $\underline{z} = \sum_{c \in \mathcal{C}} w^c \underline{z}^c \le z^*$ (`cdOption1LB_le_cddpOptVal`).
   - Formalizes the Option 2 strip and stack CD $c$-submodels `\eqref{strip-c-model}` and `\eqref{stack-c-model}` with symmetric $\frac{1}{2} G_{minj}^\omega$ splitting (omitting the stray $\forall m \in \mathcal{M}^\omega$ and $\forall n \in \mathcal{N}^\omega$ quantifiers on scalar $\alpha_0^\omega, \beta_0^\omega$ at lines 521 and 539), strip–stack duality (`CrossDockProblem.dual`), attainment of $\underline{z}_{strip}^c$ and $\underline{z}_{stack}^c$, per-cluster dominance $\underline{z}_{strip}^c + \underline{z}_{stack}^c \le \underline{z}^c$, weighted lower bound $\underline{\underline{z}} \le \underline{z} \le z^*$ on a common partition (`cdOption2LB_le_cdOption1LB`, `cdOption2LB_le_cddpOptVal`), best-of-two cross-partition lower bound $\underline{z}' = \max\{\underline{z}, \underline{\underline{z}}\} \le z^*$ (`cdBestLowerBound_le_cddpOptVal`), and a constructive witness (`exists_crossPartition_option2_gt_option1`) for the Section 6.3 cross-partition phenomenon $\underline{\underline{z}}(\text{grand}) > \underline{z}(\text{singleton})$.

5. **Lazy Heuristic Scenario Submodels and Algorithm `SCS4B` (`ScenarioSubmodel.lean`, `Matheuristic.lean`, Sections 4.3, 5, 6.2–6.3)**:
   - Formalizes basic-capacity completion (`completedStripLevel`, `completedStackLevel`, `completedDesign`), independent scenario $\omega$-submodels `\eqref{h-omega}` (`IsScenarioSubmodelFeasible`, `scenarioSubmodelOptVal`), fixed-first-stage decoupling (`cddpObj_fixed_sInf_eq`), capacity antitonicity (`scenarioSubmodelOptVal_antitone`), and Step 3 active-door pruning `\eqref{z_1}`–`\eqref{z-c}` (`prunedFirstStage`, `prunedInfraCost`, `prunedTotalCost`, `isCDDPFeasible_prunedDecision`, `cddpOptVal_le_prunedTotalCost`).
   - Formalizes Algorithm 1 (`SCS4B`): Step 0 singleton non-outsourcing pool (`step0SingletonPool`), Step 2 fallback splitting into singletons (`splitClusters`, `cdOption1LB_splitClusters_le`), Step 3 cluster-restricted pruning (`clusterCompletedDesign`, `clusterPrunedTotalCost_eq_prunedTotalCost`), Step 4 outsourcing acceptance (`outsourcingSum`, `outsourcingScenarioCount`, `IsAcceptableOutsourcing`), incumbent updates (`updateSCS4BIncumbent`), saturating positive-level increments (`incrementClusterStripLevel`, `incrementClusterStackLevel`) with strict `clusterLevelDeficit` decrease and finite trajectory bounds (`step_bound_of_clusterLevelIncrement_trajectory`), and Step 5 / Section 6.2–6.3 percentage optimality gap $GAP\%$ and goodness ratio $GR(\overline{z})$ certificates (`scs4b_option1_gap_certificate`, `scs4b_option2_gap_certificate`, `scs4b_bestOfTwo_gap_certificate`).

6. **BSC Testbed Homogenization and Benchmark Dimensions (`TestbedDimensions.lean`, Sections 6.1–6.2)**:
   - Formalizes Basic Scenario Cluster (BSC) merged-instance disruption homogenization (`IsBSCHomogenized`, fixing $D_i^\omega = 1$ on $i \in \mathcal{I} \setminus \mathcal{I}_{b(\omega)}$ and $D_j^\omega = 1$ on $j \in \mathcal{J} \setminus \mathcal{J}_{b(\omega)}$ for each scenario $\omega \in \Omega_{b(\omega)}$), active constraint and `#nz` nonzero counts (`lipActiveConstraintCount`, `lipNonzeroCount`), closed-form merged-BSC evaluators (`mergedLIPDimensions`, `lipDimensions_eq_merged_of_isBSCHomogenized`), exact verification of the Table 1–2 instance and largest-cluster dimensions across `I1`–`I8` (`benchmarkLIPDimensions_singleBSC`, `benchmarkLIPDimensions_mergedBSC`, `benchmarkClusterDimensions`; see [Formalization Notes](#formalization-notes) for row `I7`), and a concrete multi-BSC witness (`homogenizedTwoBSC_witness`).
   - Empirical CPLEX v12.8 / C++ wall-clock runtime measurements and randomized testbed solver outputs in Tables 3–4 are external computational experiments rather than mathematical theorems; their underlying LP relaxation bound $z_{LP}$, lower bounds $\underline{z}, \underline{\underline{z}}, \underline{z}'$, percentage gap $GAP\%$, and goodness ratio $GR(\overline{z})$ formulas and inequalities are formalized.

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2403.03686v1`) | Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, `\eqref{CDDP-obj}` (`\eqref{Qa}`–`\eqref{Qb}`), `\eqref{CDDP-cons}` (`\eqref{Q1}`–`\eqref{Q130}`) | `Model.lean` | `CrossDockProblem`, `FirstStageDesign`, `ScenarioAssignment`, `CDDPDecision`, `CrossDockProblem.eligStrip`, `CrossDockProblem.eligStack`, `CrossDockProblem.cddpObj`, `CrossDockProblem.IsCDDPFeasible`, `IsScenarioOutsourcing`, `IsOutsourcingDecision`, `CrossDockProblem.mem_eligStrip_of_raw_cap`, `CrossDockProblem.mem_eligStack_of_raw_cap`, `CrossDockProblem.cddpOptVal`, `CrossDockProblem.exists_cddp_optimal` |
| Sec. 3, `\eqref{LIP-obj}`, `\eqref{LIP-cons}` (`\eqref{LIP1}`–`\eqref{LIP4}`) | `Linearization.lean` | `LIPDecision`, `toLIPDecision`, `CrossDockProblem.lipObj`, `CrossDockProblem.IsScenarioRLTFeasible`, `CrossDockProblem.IsLIPFeasible`, `CrossDockProblem.IsLIPFeasible.v_eq_mul`, `CrossDockProblem.cddpFeasibleEquivLIPFeasible`, `CrossDockProblem.lipOptVal_eq_cddpOptVal`, `CrossDockProblem.exists_lip_optimal` |
| Sec. 4.1 | `ClusterDecomposition.lean` | `scenarioNodeCard`, `step1Clusters`, `isScenarioDisjointCover_step1Clusters`, `exists_twoStep_cluster_partition` |
| Sec. 4.2.1, `\eqref{c-model}`, `\eqref{lb}` | `ClusterDecomposition.lean` | `CrossDockProblem.clusterStripDoors`, `CrossDockProblem.clusterStackDoors`, `CrossDockProblem.clusterWeight`, `CrossDockProblem.condScenarioWeight`, `CrossDockProblem.cdOption1ClusterObj`, `CrossDockProblem.IsCDOption1ClusterFeasible`, `CrossDockProblem.exists_cdOption1Cluster_optimal`, `CrossDockProblem.cdOption1LB`, `CrossDockProblem.cdOption1LB_refinement_le`, `CrossDockProblem.cdOption1LB_le_cddpOptVal` |
| Sec. 4.2.2, `\eqref{strip-c-model}`, `\eqref{stack-c-model}`, `\eqref{lb-week}` | `StripStackRelaxation.lean` | `StripClusterDecision`, `StackClusterDecision`, `CrossDockProblem.stripClusterObj`, `CrossDockProblem.stackClusterObj`, `CrossDockProblem.IsStripClusterFeasible`, `CrossDockProblem.IsStackClusterFeasible`, `CrossDockProblem.stripClusterOptVal_add_stackClusterOptVal_le_cdOption1ClusterOptVal`, `CrossDockProblem.cdOption2LB`, `CrossDockProblem.cdOption2LB_le_cdOption1LB`, `CrossDockProblem.cdOption2LB_le_cddpOptVal` |
| Sec. 4.3, `\eqref{h-omega}` (`\eqref{h1}`, `\eqref{h7}`, `\eqref{h10}`) | `ScenarioSubmodel.lean` | `designOfLevels`, `completedStripLevel`, `completedStackLevel`, `completedDesign`, `CrossDockProblem.IsScenarioSubmodelFeasible`, `CrossDockProblem.scenarioSubmodelOptVal`, `CrossDockProblem.exists_scenarioSubmodel_optimal`, `CrossDockProblem.cddpObj_fixed_sInf_eq`, `CrossDockProblem.scenarioSubmodelOptVal_antitone` |
| Sec. 5, Algorithm 1, `\eqref{z_1}`–`\eqref{z-c}` | `ScenarioSubmodel.lean`, `Matheuristic.lean` | `usedClusterStripDoors`, `usedClusterStackDoors`, `prunedFirstStage`, `CrossDockProblem.prunedInfraCost`, `CrossDockProblem.prunedTotalCost`, `CrossDockProblem.cddpOptVal_le_prunedTotalCost`, `CrossDockProblem.step0SingletonPool`, `splitClusters`, `clusterCompletedDesign`, `IsAcceptableOutsourcing`, `CrossDockProblem.updateSCS4BIncumbent`, `incrementClusterStripLevel`, `incrementClusterStackLevel`, `step_bound_of_clusterLevelIncrement_trajectory` |
| Sec. 6.1–6.2 (`\label{sec:testbed-gen}`, `\label{tb:1}`–`\label{tb:3}`), LP bound $z_{LP}$ & dimensions | `Linearization.lean`, `TestbedDimensions.lean` | `CrossDockProblem.IsLIPLPRelaxFeasible`, `CrossDockProblem.lipLPOptVal_le_cddpOptVal`, `CrossDockProblem.IsBSCHomogenized`, `CrossDockProblem.lipActiveConstraintCount`, `CrossDockProblem.lipNonzeroCount`, `CrossDockProblem.lipDimensions_eq_merged_of_isBSCHomogenized`, `benchmarkLIPDimensions_singleBSC`, `benchmarkLIPDimensions_mergedBSC`, `benchmarkClusterDimensions` |
| Sec. 6.2–6.3, $\underline{z}'$, $GAP\%$, $GR(\overline{z})$, & cross-partition bound | `StripStackRelaxation.lean`, `Matheuristic.lean` | `CrossDockProblem.cdBestLowerBound`, `CrossDockProblem.cdBestLowerBound_le_cddpOptVal`, `exists_crossPartition_option2_gt_option1`, `percentageOptimalityGap`, `goodnessRatio`, `CrossDockProblem.scs4b_option1_gap_certificate`, `CrossDockProblem.scs4b_option2_gap_certificate`, `CrossDockProblem.scs4b_bestOfTwo_gap_certificate` |

## Module Structure

### Paper Modules (`Papers/arxiv_2403_03686/`)

- `Papers/arxiv_2403_03686.lean` — Umbrella module re-exporting all seven paper modules.
- `Papers/arxiv_2403_03686/Model.lean` — Two-stage stochastic binary quadratic model `CDDP-TS`, capacity-based door preprocessing, outsourcing characterization, attainment of $z^*$, and concrete two-door witness.
- `Papers/arxiv_2403_03686/Linearization.lean` — Sherali–Adams RLT1 MILP reformulation `LIP`, exact equivalence with `CDDP-TS`, continuous LP relaxation $z_{LP}$, and uniform dimension formulas.
- `Papers/arxiv_2403_03686/ClusterDecomposition.lean` — Two-step scenario cluster generation and Option 1 Scenario Cluster Decomposition $c$-submodels (`\eqref{c-model}`, `\eqref{lb}`).
- `Papers/arxiv_2403_03686/StripStackRelaxation.lean` — Option 2 strip- and stack-door $c$-submodels (`\eqref{strip-c-model}`, `\eqref{stack-c-model}`, `\eqref{lb-week}`), best-of-two bound $\underline{z}'$, and constructive cross-partition strict-dominance witness.
- `Papers/arxiv_2403_03686/ScenarioSubmodel.lean` — Lazy Heuristic basic-capacity completion, independent scenario $\omega$-submodels (`\eqref{h-omega}`), and Step 3 active-door pruning (`\eqref{z_1}`–`\eqref{z-c}`).
- `Papers/arxiv_2403_03686/Matheuristic.lean` — Algorithm `SCS4B` Steps 0–5, singleton pool and splitting, outsourcing threshold acceptance, saturating capacity-level increments, $GAP\%$, and goodness ratio $GR(\overline{z})$.
- `Papers/arxiv_2403_03686/TestbedDimensions.lean` — Basic Scenario Cluster (BSC) disruption homogenization, active constraint and `#nz` nonzero counts, merged-BSC dimension theorem, and Table 1–2 benchmark dimensions `I1`–`I8`.

### Supporting `PaperLib` Modules

- `PaperLib/Optimization/IntegerProgramming/MultipleChoiceRLT.lean` — Multiple-choice RLT1 bilinear linearization and Guignard symmetric row–column half-splitting.
- `PaperLib/Optimization/StochasticProgramming/ClusterRelaxation.lean` — Scenario disjoint covers, two-step clustering, conditional weights, nonanticipativity cluster relaxations, and fixed-first-stage separability.
