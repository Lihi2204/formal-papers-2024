# Formalization of `arXiv:2403.19471v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Merve Bodur, Timothy C. Y. Chan, and Ian Yihang Zhu, *Network Flow Models for Robust Binary Optimization with Selective Adaptability* (`arXiv:2403.19471v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Formalization Notes

The notes below record six localized mathematical discrepancies identified while formalizing Merve Bodur, Timothy C. Y. Chan, and Ian Yihang Zhu, *Network Flow Models for Robust Binary Optimization with Selective Adaptability* (`arXiv:2403.19471v1`). Every item cites the compiled `.tex` location in `arXiv:2403.19471v1`, includes a compiling Lean 4 counterexample on genuine domain objects satisfying the paper's standing assumptions, and verifies the corresponding mathematical repair.

---

### 1. Swapped State-Merging Polarity for Knapsack Diagrams (Example 3, `main.tex` lines 470–472)

- **Printed statement**: Referring to the knapsack recursive formulation in Example 1 (`main.tex` lines 343–345), where $\mathcal{Y} = \{\mathbf{y} \in \{0,1\}^n \mid \sum_{i=1}^n g_i y_i \le h\}$, initial state $S_1 = 0$, transition $T_i(S, y_i) = S + g_i y_i$, and feasible action set $Q_i(S) = \{y_i \in \{0,1\} \mid S + g_i y_i \le h\}$, Example 3 (`main.tex` lines 470–472) states that assigning a merged node the **minimum** of the merged states produces a *restricted* decision diagram and assigning the **maximum** produces a *relaxed* decision diagram.
- **Note**: Because the state $S$ records accumulated knapsack weight used so far, smaller state values allow strictly more future items ($S + g_i y_i \le h$ is weaker). Consequently, `min` state merging yields a *relaxed* decision diagram (superset of feasible completions) and `max` state merging yields a *restricted* decision diagram (subset of feasible completions). Notably, the authors apply the corrected `min`-merge convention for relaxed diagrams in Section 6.1 (`main.tex` line 662).
- **Lean counterexamples**:
  - `Papers.arxiv_2403_19471.errata1_minStateMerge_not_restricted` (`Approximations.lean`): on `![1, 2] ⬝ᵥ y ≤ 2` (`g ≥ 0`) with width bound `W = 1`, merging with `minStateMerge` admits the infeasible vector `![1, 1]`.
  - `Papers.arxiv_2403_19471.errata1_maxStateMerge_not_relaxed` (`Approximations.lean`): on the same instance, merging with `maxStateMerge` omits the feasible vector `![0, 1]`.
  - General two-variable counterexamples also appear in `Optimization.not_isRestrictedFor_minMerged_knapsack_two` and `Optimization.not_isRelaxedFor_maxMerged_knapsack_two` (`PaperLib/Optimization/DecisionDiagram/KnapsackMerging.lean`).
- **Formalization**: Swap the two assignments (`minStateMerge` for relaxed diagrams, `maxStateMerge` for restricted diagrams), proved unconditionally under `0 ≤ g` in `isRelaxedFor_widthBasedDD_minStateMerge`, `isRestrictedFor_widthBasedDD_maxStateMerge`, `isRelaxedFor_distanceBasedDD_minStateMerge`, and `isRestrictedFor_distanceBasedDD_maxStateMerge` (`Approximations.lean`).

---

### 2. Omitted Dual Nonnegativity $\boldsymbol{\lambda} \ge \mathbf{0}$ in Network Flow MILPs (Model (8), `main.tex` line 383; also Models (10), (11), and (12))

- **Printed statement**: While Proposition 2 (Model (5), `main.tex` line 295) explicitly constrains the LP dual multiplier vector by $\boldsymbol{\lambda} \ge \mathbf{0}$, Model (8) (Proposition 3, `main.tex` lines 378–384) omits $\boldsymbol{\lambda} \ge \mathbf{0}$, and the same constraint is omitted in Models (10) (Proposition 4, `main.tex` lines 501–508), (11) (Proposition 5, `main.tex` lines 531–538), and (12) (Proposition 6, `main.tex` lines 556–565).
- **Note**: In LP dualization of $\max_{\mathbf{T}\boldsymbol{\xi} \le \mathbf{d}} \boldsymbol{\xi}^\top \mathbf{y}$ over $\mathbf{T}\boldsymbol{\xi} \le \mathbf{d}$, nonnegativity $\boldsymbol{\lambda} \ge \mathbf{0}$ is required. Whenever $\mathbf{T}^\top$ has a nontrivial kernel vector $\mathbf{v}$ with $\mathbf{d}^\top \mathbf{v} \ne 0$, omitting $\boldsymbol{\lambda} \ge \mathbf{0}$ creates a homogeneous improving ray driving $\mathbf{d}^\top \boldsymbol{\lambda} \to -\infty$. In particular, in the paper's own Example 2 (`main.tex` lines 406–430), $\mathbf{T}^\top \mathbf{1}_6 = \mathbf{0}$ while $\mathbf{d}^\top \mathbf{1}_6 = \delta > 0$, so setting $\boldsymbol{\lambda} = -t\mathbf{1}_6$ ($t \ge 0$) leaves all printed constraints satisfied and sends the objective to $-\infty$.
- **Lean counterexample**:
  - `Papers.arxiv_2403_19471.not_bddBelow_monoAdaptUnrestrictedDualObjSet_ex2` and `Papers.arxiv_2403_19471.unbounded_monoAdapt_without_dual_nonneg` (`NetworkFlowReformulation.lean`): prove on Example 2 (`fig1KnapsackBDD`, `ex2UncertaintyMatrix`, any `δ > 0`) that omitting `0 ≤ lam` renders the objective set unbounded below (`¬ BddBelow`), whereas restoring `0 ≤ lam` makes it nonempty, bounded below, and equal to `arboOptVal`. Since `fig1KnapsackBDD` is exact (hence both restricted and relaxed), the same ray applies verbatim to Models (10), (11), and (12) without `0 ≤ lam`.
- **Formalization**: Retain `0 ≤ lam` in `MonoAdaptFeasible`, `InnerApproxFeasible`, `OuterApproxFeasible`, and `MultiNetworkFeasible`, restoring exact reformulation (`arboOptVal_eq_monoAdaptOptVal`) and primal/dual bounds (`arboOptVal_le_innerApproxOptVal`, `outerApproxOptVal_le_arboOptVal`, `multiNetworkOptVal_le_arboOptVal`).

---

### 3. Numerator Sign in Model-Based Optimality Gap for Minimization (Eq. (14), `main.tex` line 621)

- **Printed statement**: In Section 5.4, where Problem (1) (`main.tex` line 175) is a minimization problem (with `dual bound ≤ z^* ≤ z(\hat{\mathbf{x}})`), Eq. (14) (`main.tex` line 621) defines the model-based optimality gap as
  $$
  \frac{\text{dual bound} - z(\hat{\mathbf{x}})}{z(\hat{\mathbf{x}})} \cdot 100
  $$
  and states that it is an upper bound on the true optimality gap.
- **Note**: For minimization problems with positive objective values $0 < \text{dual bound} < z^* < z(\hat{\mathbf{x}})$, the printed numerator $\text{dual bound} - z(\hat{\mathbf{x}})$ is negative, so the printed quantity is negative and strictly *less* than the true optimality gap $(z(\hat{\mathbf{x}}) - z^*) / z(\hat{\mathbf{x}}) \cdot 100 > 0$. (The printed numerator $\text{dual bound} - z(\hat{\mathbf{x}})$ is instead the maximization convention used later in Section 6, where $z(\hat{\mathbf{x}}) \le z^* \le \text{dual bound}$.)
- **Lean counterexamples**:
  - `Papers.arxiv_2403_19471.errata3_paperPrintedOptGap_lt_minTrueOptGap` (`Approximations.lean`): proves `paperPrintedOptGap dualBound zHat < 0 < minTrueOptGap zStar zHat` whenever `0 < dualBound < zStar < zHat`.
  - `Papers.arxiv_2403_19471.errata3_concrete_arbo_optGap_counterexample` (`Approximations.lean`): constructs an explicit ARBO instance with relaxed decision diagram `Dout` where `dualBound = 2`, `zStar = 3`, `zHat = 4`, so `paperPrintedOptGap = -50 < 25 = minTrueOptGap`, while the repaired model gap equals `50 ≥ 25`.
- **Formalization**: Use `(zHat - dualBound) / zHat * 100` (`minModelOptGap`) for minimization (`minTrueOptGap_le_minModelOptGap`, `minTrueOptGap_arbo_le_minModelOptGap_outerApprox`), while keeping `(dualBound - zHat) / zHat * 100` (`maxTrueOptGap_le_paperPrintedOptGap`) for maximization in Section 6.

---

### 4. Inequality vs. Equality in the Intermediate Capital Budgeting Adversarial Dual (Section EC.2.1, `main.tex` line 1119 vs. line 1129)

- **Printed statement**: In deriving the network flow formulation for the complete capital budgeting problem (`\Xi = [-1, 1]^M`), the intermediate LP dual at `main.tex` line 1119 prints
  $$
  \lambda^1_m - \lambda^2_m \le \sum_{i \in \mathcal{N}} \left(\frac{Q_{i,m}}{2}\right)\bar{p}_i\big((1-f)x_i + f y_i\big) \quad \forall m \in \mathcal{M},
  $$
  before replacing $\le$ with $=$ in the final network flow model at `main.tex` line 1129.
- **Note**: Because each risk factor $\xi_m \in [-1, 1]$ is unbounded in sign (subject only to $\xi_m \ge -1$ and $\xi_m \le 1$), the dual constraints corresponding to $\xi_m$ must be **equalities**. Relaxing $=$ to $\le$ permits $\lambda^1_m = \lambda^2_m = 0$ whenever the exposure $\beta_m \ge 0$, raising the intermediate dual optimum to $0$ while the true box minimum $-\sum_m |\beta_m|$ is strictly negative.
- **Lean counterexample**:
  - `Papers.arxiv_2403_19471.errata_ec2_box_dual_ineq_ne_primal` (`CapitalBudgeting.lean`): constructs a concrete $n = 1, M = 1$ capital budgeting exposure vector with `β 0 = 1`, proving that both the primal minimum over `[-1, 1]^1` and the equality dual `cbBoxDualOptVal β` equal `-1`, whereas the printed inequality dual `sSup (cbBoxDualIneqObjSet β)` equals `0`.
- **Formalization**: Enforce equality `lam1 m - lam2 m = β m` (`CBBoxDualFeasible`), yielding strong duality `cbBoxAdversarialDual` and exact reformulation `cbCompleteOptVal_eq_cbExactNFOptVal` (`CapitalBudgeting.lean`).

---

### 5. Minimization vs. Maximization in Capital Budgeting $K$-Adaptability (Section EC.2.2, `main.tex` lines 1161, 1170, 1181)

- **Printed statement**: In Section EC.2.2 (`main.tex` lines 1161, 1170, 1181), the dual of the inner minimization $\min_{\boldsymbol{\xi}, \tau} \tau$ (`main.tex` lines 1151–1155) at lines 1161 and 1170, as well as the resulting linearized $K$-adaptability MILP at line 1181, print `\min` instead of `\max` with objective $-(\sum_{m \in \mathcal{M}} \lambda^1_m + \lambda^2_m) + \dots$ over $\boldsymbol{\lambda}^1, \boldsymbol{\lambda}^2 \in \mathbb{R}^M_+$. (The intermediate step at line 1164 also omits nonnegativity on $\boldsymbol{\lambda}^1, \boldsymbol{\lambda}^2, \boldsymbol{\pi}$, which the authors include at line 1173.)
- **Note**: Because $\boldsymbol{\lambda}^1$ and $\boldsymbol{\lambda}^2$ enter the constraints solely through their difference $\lambda^1_m - \lambda^2_m$, adding $(t, \dots, t)$ ($t \ge 0$) to both $\boldsymbol{\lambda}^1$ and $\boldsymbol{\lambda}^2$ preserves every constraint while decreasing the objective by $-2Mt \to -\infty$. Consequently, for every $M \ge 1$ and every feasible instance, the printed minimization objective is unbounded below (`-∞`). Since the outer capital budgeting problem is a maximization problem, the inner dual and monolithic $K$-adaptability MILP must maximize rather than minimize.
- **Lean counterexamples**:
  - `Papers.arxiv_2403_19471.errata4a_cbKAdapt_printed_min_not_bddBelow` (`CapitalBudgetingKAdapt.lean`): proves `¬ BddBelow (cbKAdaptObjSet ...)` whenever `1 ≤ M` and the constraint set is nonempty.
  - `Papers.arxiv_2403_19471.errata4a_cbKAdapt_concrete_unbounded` (`CapitalBudgetingKAdapt.lean`): exhibits an explicit $n = 1, M = 1, K = 1$ capital budgeting instance whose objective set is nonempty and bounded above (valid maximization MILP) yet unbounded below.
- **Formalization**: Maximize the linearized objective (`cbKAdaptDualOptVal := sSup ...`, `cbKAdaptOptVal := sSup ...`), restoring inner minimax duality `cbKAdaptInnerVal_eq_cbKAdaptDualOptVal` and the primal lower bound `cbKAdaptOptVal_le_cbCompleteOptVal` (`CapitalBudgetingKAdapt.lean`).

---

### 6. Omitted Simplex Nonnegativity $\boldsymbol{\mu} \ge \mathbf{0}$ in Robust Assignment $K$-Adaptability (Section EC.3.3, `main.tex` lines 1315 & 1335)

- **Printed statement**: In the dual of the inner $K$-adaptability maximization problem (`main.tex` lines 1311–1316) and in the resulting linearized MILP (`main.tex` lines 1327–1336), the dual multiplier vector for the $K$ constraints $\tau \le -\boldsymbol{\xi}^\top \mathbf{y}^k$ is written as $\boldsymbol{\mu} \in \mathbb{R}^K$ rather than $\boldsymbol{\mu} \in \mathbb{R}^K_+$.
- **Note**: Because each constraint $\tau \le -\boldsymbol{\xi}^\top \mathbf{y}^k$ is an inequality, strong duality requires $\boldsymbol{\mu} \ge \mathbf{0}$ (so that $\boldsymbol{\mu}$ lies in the unit simplex). Without $\boldsymbol{\mu} \ge \mathbf{0}$:
  1. In the unlinearized inner dual (`main.tex` lines 1311–1316), whenever $\boldsymbol{\xi}^0 > \mathbf{0}$ and two recourse vectors satisfy $\mathbf{0} \le \mathbf{y}^{k_1} \le \mathbf{y}^{k_0}$ with strict inequality at some coordinate $i_0$, the ray $\boldsymbol{\mu}(t) = (1 + t)\mathbf{e}_{k_0} - t\mathbf{e}_{k_1}$ ($t \ge 0$) remains dual feasible and drives the minimization objective to $-\infty$.
  2. In the linearized MILP (`main.tex` lines 1327–1336), combining $\mathbf{q}^k \in \mathbb{R}^{|\mathcal{S}|}_+$ (`line 1335`) with $q^k_i \le \mu_k$ (`line 1331`) forces $\mu_k \ge 0$ whenever $|\mathcal{S}| \ge 1$, making any assignment with $\mu_k < 0$ infeasible despite $\boldsymbol{\mu} \in \mathbb{R}^K$.
- **Lean counterexamples**:
  - `Papers.arxiv_2403_19471.errata4b_rapKAdapt_infeasible_of_mu_neg` (`RobustAssignmentKAdapt.lean`): proves infeasibility of any McCormick-linearized state with `1 ≤ n` and `μ k < 0`.
  - `Papers.arxiv_2403_19471.errata4b_rapKAdapt_dual_unbounded_without_mu_nonneg` (`RobustAssignmentKAdapt.lean`): proves nonemptiness and unboundedness below of the unlinearized dual without `0 ≤ μ`.
  - `Papers.arxiv_2403_19471.errata4b_rapKAdapt_concrete_dual_unbounded` (`RobustAssignmentKAdapt.lean`): constructs a concrete $n = 1, L = 1, M = 1, K = 2$ bipartite assignment instance where both recourse vectors belong to `rapAssignmentSet`, the unrestricted-$\mu$ dual is unbounded below, and the `0 ≤ μ` dual equals `rapKAdaptInnerVal ≥ -3`.
- **Formalization**: Enforce `0 ≤ μ` alongside `∑ k, μ k = 1` (`RAPKAdaptDualFeasible`), restoring exact inner minimax/LP duality `rapKAdaptInnerVal_eq_rapKAdaptDualOptVal` and the primal bounds `rapMinMaxMinOptVal_le_rapKAdaptMinOptVal` and `neg_rapKAdaptMinOptVal_le_rapMaxMinMaxOptVal` (`RobustAssignmentKAdapt.lean`).

## Source & Attribution

- **Title**: *Network Flow Models for Robust Binary Optimization with Selective Adaptability*
- **Author(s)**: Merve Bodur, Timothy C. Y. Chan, Ian Yihang Zhu
- **Copyright**: Copyright © 2024 Merve Bodur, Timothy C. Y. Chan, Ian Yihang Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19471 (`arXiv:2403.19471v1`); arXiv math.OC (2024-03-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every declaration in `Papers.arxiv_2403_19471` and its underlying `PaperLib.Optimization.DecisionDiagram` modules compiles strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source Coverage**: The formalization covers the entire compiled TeX source of `arXiv:2403.19471v1` (`main.tex` through `\end{document}` at line 1347, `StyleFiles/Definitions.tex`, `Lit_Review.tex`, `BDD_ex.tex`, `DD_algorithm.tex`, `DD_newmerge_algorithm.tex`, and `Appendicies/App_Proofs.tex`), including all mathematical definitions, propositions, lemmas, algorithms, worked examples (including Figure 1's 12-node, 20-arc TikZ BDD), Electronic Companion derivations (EC.1–EC.3), and verified repairs with compiling counterexamples for six source discrepancies documented in `## Formalization Notes`.
- **Computational Benchmarks**: Empirical Python/NetworkX/Gurobi timing tables and plots (Tables 1–7, Figures 2 and 4, and empirical runtime comparisons in Sections 6 and EC.2.3) are outside the scope of this formalization; all mathematical formulations, bounds, and algorithms underlying those experiments are formalized.

## Module Map

### Paper Modules (`Papers/arxiv_2403_19471/`)

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2403_19471/Defs.lean) | Sec. 3.1–3.2, App. A | ARBO Problem (1), selective adaptability (Eq. (2)), budgeted adaptability, WLOG auxiliary-variable reduction, Lemma 1 |
| [SelectiveAdaptability.lean](Papers/arxiv_2403_19471/SelectiveAdaptability.lean) | Sec. 3.3, App. A | Model (3), Proposition 1 (Model (4)), Proposition 2 (Model (5)), Remarks 1–2, non-degenerate `Fin 2` witness |
| [NetworkFlowReformulation.lean](Papers/arxiv_2403_19471/NetworkFlowReformulation.lean) | Sec. 4, `BDD_ex.tex` | Proposition 3 (Model (8)), knapsack BDD exactness (Example 1), Figure 1 reduced BDD, Example 2 (Model (9)), dual-nonnegativity counterexample |
| [Approximations.lean](Papers/arxiv_2403_19471/Approximations.lean) | Sec. 5, App. A | Width- & distance-based compilation (Algorithms 1–2), primal/dual bounds (Propositions 4–5 / Models (10)–(11)), constraint decoupling (Proposition 6 / Model (12)), evaluation oracle (Eq. (13)) & optimality gap (Eq. (14)), Formalization Notes 1 & 3 counterexamples |
| [CapitalBudgeting.lean](Papers/arxiv_2403_19471/CapitalBudgeting.lean) | Sec. 6.1, Sec. EC.2.1 | Simplified & complete capital budgeting (Model (15)), box LP duality, intermediate-dual inequality counterexample, exact/relaxed NF bounds |
| [CapitalBudgetingKAdapt.lean](Papers/arxiv_2403_19471/CapitalBudgetingKAdapt.lean) | Sec. EC.2.2 | McCormick envelope, capital budgeting $K$-adaptability duality & primal bound, Formalization Notes 5 counterexamples |
| [RobustAssignment.lean](Papers/arxiv_2403_19471/RobustAssignment.lean) | Sec. 6.2, Fig. 3, EC.3.1–EC.3.2 | Bipartite assignment, vector-state recursive BDD (`Exact NF`), adversarial LP dualization, agent-degree integral polytope, `Multi NF` dual bound |
| [RobustAssignmentKAdapt.lean](Papers/arxiv_2403_19471/RobustAssignmentKAdapt.lean) | Sec. EC.3.3 | Robust assignment $K$-adaptability duality & primal bound, Formalization Notes 6 counterexamples |

### Reusable Library Modules (`PaperLib/Optimization/DecisionDiagram/`)

| Module | Mathematical Content |
|:--- |:--- |
| [BinaryDiagram.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/DecisionDiagram/BinaryDiagram.lean) | Layered binary decision diagrams (`DecisionDiagram n`), root-to-terminal paths, exact/restricted/relaxed predicates, bottom-up node reduction preserving `solutionSet` |
| [NetworkFlow.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/DecisionDiagram/NetworkFlow.lean) | Node-arc incidence matrices, unit-flow path decomposition, `flowProjection = convexHull ℝ solutionSet`, extreme-point integrality, strict incomparability between `flowProjection` and LP relaxation |
| [StateTransition.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/DecisionDiagram/StateTransition.lean) | Generic dynamic-programming `RecursiveFormulation n σ`, exact/width-merged/width-discarded/distance-merged compilation and reduction, completion-relaxing/restricting merge conditions |
| [KnapsackMerging.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/DecisionDiagram/KnapsackMerging.lean) | Greedy maximal bounded state partitioning, `knapsackRecursiveFormulation`, `minStateMerge` / `maxStateMerge` relaxation/restriction proofs and counterexamples |

## Source-to-Lean Result Index

| Compiled Source Item (`arXiv:2403.19471v1`) | Primary Lean Declarations |
|:--- |:--- |
| Problem (1) & Def. 1 (Eq. (2)) | `arboOptVal`, `AreDisjointLinking`, `selectiveLinkingSet`, `arboOptVal_budgeted_anti`, `arboOptVal_aug_eq` |
| Lemma 1 | `convexHull_inter_selectiveLinkingSet_of_linked_binary`, `convexHull_inter_selectiveLinkingSet`, `exists_convexHull_inter_selectiveLinkingSet_ne_of_fractional` |
| Model (3), Prop. 1 & Model (4) | `arboOptVal_eq_mono1OptVal`, `mono1OptVal_eq_monoSimpOptVal_of_linked_binary`, `mono1OptVal_eq_monoSimpOptVal`, `continuousRecourseOptVal_anti` |
| Proposition 2 (Model (5)) & Remarks 1–2 | `mono1OptVal_eq_compactMIPOptVal`, `selectiveAdaptability_fin_two_witness` (with mixed-integer/convex extensions in `Defs` & `SelectiveAdaptability`) |
| Example 1 | `knapsackSet_eq_binaryConstraintSet`, `isExactFor_toExactBDD_knapsack`, `isExactFor_reduce_toExactBDD_knapsack`, `solutionSet_knapsackTerminalMergedFormulation` |
| Proposition 3 (Model (8)) | `arboOptVal_eq_monoAdaptOptVal`, `unbounded_monoAdapt_without_dual_nonneg` |
| Example 2 (Model (9)) & Figure 1 | `fig1KnapsackBDD`, `oneArcGlobalIndices_fig1KnapsackBDD`, `outgoingSig_injective_fig1KnapsackBDD`, `isExactFor_fig1KnapsackBDD`, `ex2_arboOptVal_eq_monoAdaptOptVal` |
| Algorithm 1 & Example 3 | `widthBasedDD`, `widthDiscardedDD`, `isRelaxedFor_widthBasedDD_minStateMerge`, `isRestrictedFor_widthBasedDD_maxStateMerge`, `errata1_minStateMerge_not_restricted`, `errata1_maxStateMerge_not_relaxed` |
| Algorithm 2 & Example 4 | `distanceBasedDD`, `greedyDistancePartition_bounds`, `isRelaxedFor_distanceBasedDD_minStateMerge`, `isRestrictedFor_distanceBasedDD_maxStateMerge` |
| Proposition 4 (Model (10)) | `innerApprox_firstStage_feasible`, `arboWorstCaseVal_le_of_innerApproxFeasible`, `arboOptVal_le_innerApproxOptVal` |
| Proposition 5 (Model (11)) | `compactMIPOptVal_le_outerApproxOptVal`, `outerApproxOptVal_le_arboOptVal`, `exists_rel_and_outer_flowProjection_incomparable` |
| Proposition 6 (Model (12)) | `convexHull_subset_multiNetworkRecourse`, `compactMIPOptVal_le_multiNetworkOptVal`, `multiNetworkOptVal_le_arboOptVal`, `twoKnapsack_multiNetworkOptVal_sandwich` |
| Sec. 5.4 Evaluation Oracle (Eq. (13)) & Eq. (14) | `eval_sandwich_bounds`, `eval_stopping_eq`, `eval_terminates_le_card`, `minTrueOptGap_le_minModelOptGap`, `errata3_paperPrintedOptGap_lt_minTrueOptGap`, `errata3_concrete_arbo_optGap_counterexample` |
| Sec. 6.1 & EC.2.1 Capital Budgeting (Model (15)) | `cbSimpOptVal_eq_neg_arboOptVal`, `cbSimpOptVal_le_distanceMerged_knapsack`, `cbSimpOptVal_eq_exact_knapsack`, `cbBoxAdversarialDual`, `errata_ec2_box_dual_ineq_ne_primal`, `cbCompleteOptVal_le_cbNFOptVal_of_isRelaxedFor`, `cbCompleteOptVal_eq_cbExactNFOptVal` |
| Sec. EC.2.2 Capital Budgeting $K$-Adaptability (Formalization Notes 5) | `mccormick_bilinear_iff`, `cbKAdaptInnerVal_eq_cbKAdaptDualOptVal`, `cbKAdaptOptVal_le_cbCompleteOptVal`, `errata4a_cbKAdapt_printed_min_not_bddBelow`, `errata4a_cbKAdapt_concrete_unbounded` |
| Sec. 6.2 & EC.3.1–EC.3.2 Robust Assignment (Model (16)) | `solutionSet_rapRecursiveFormulation`, `rapStaticOptVal_le_rapMaxMinMaxOptVal`, `rapAdversarialDual_eq`, `rapMaxMinMaxOptVal_eq_neg_rapExactNF_reduced`, `rapAgentDegreePolytope_eq_convexHull`, `rapMaxMinMaxOptVal_le_neg_rapMultiNF_knapsack` |
| Sec. EC.3.3 Robust Assignment $K$-Adaptability (Formalization Notes 6) | `rapKAdaptInnerVal_eq_rapKAdaptDualOptVal`, `neg_rapKAdaptMinOptVal_le_rapMaxMinMaxOptVal`, `errata4b_rapKAdapt_infeasible_of_mu_neg`, `errata4b_rapKAdapt_dual_unbounded_without_mu_nonneg`, `errata4b_rapKAdapt_concrete_dual_unbounded` |
