# Optimal Probabilistic Feature Shifts for Reclassification in Tree Ensembles (`arXiv:2412.03722v1`)

Lean 4 formalization of the mathematical definitions, optimization formulations, structural
equivalences, probability perturbation laws, immutable-feature invariance theorems, and
feature-importance ranking properties of Víctor Blanco, Alberto Japón, Justo Puerto, and Peter
Zhang, *"Optimal probabilistic feature shifts for reclassification in tree ensembles"*,
`arXiv:2412.03722v1` (2024).

## Formalization Notes

The notes below record two statement discrepancies in the compiled LaTeX source
`fs_arxiv.tex` of Víctor Blanco, Alberto Japón, Justo Puerto, and
Peter Zhang, *"Optimal probabilistic feature shifts for reclassification in tree ensembles"*,
`arXiv:2412.03722v1` (2024), together with the compiling counterexamples and amended formulations
in `Papers.arxiv_2412_03722` verified under standard Lean axioms.

---

### 1. Real-Valued Majority Offset $\frac{R}{2} + 1$ in Non-Essential Tree Count `\eqref{c_9}`

- **Source location**: `fs_arxiv.tex`, Section 3.1,
  line 344, Constraint `\eqref{c_9}` (also referenced in `Max-path` at line 368, `Min-path` at
  lines 390 and 401, and `κ-path` at lines 460 and 480).
- **Source statement**: For an ensemble of $R = |\mathcal{R}|$ equally weighted binary trees, the
  non-essential positive-vote indicators $\gamma^r \in \{0, 1\}$ are constrained by
  $$\sum_{r \in \mathcal{R}} \gamma^r \le \sum_{r \in \mathcal{R}} \sum_{l \in \tau_l^r : \iota_l^r = k^*} z_l^r - \left(\frac{R}{2} + 1\right).$$
- **Note**: When $R = 2m + 1$ is odd (for instance $R = 3$, or $R = 25$ in the
  Section 4 ensemble at `fs_arxiv.tex:530, 588`), a strict majority of unit-weighted trees requires
  $m + 1 = \lfloor R / 2 \rfloor + 1$ favorable votes, which satisfies the majority-voting
  constraint `\eqref{c_4}` ($m + 1 \ge m$). In real arithmetic, however, $\frac{R}{2} + 1 =
  m + \frac{3}{2} > m + 1$. For any valid feature shift classified into $k^*$ by an exact
  $(m + 1)$-to-$m$ vote, the right-hand side of `\eqref{c_9}` evaluates to
  $(m + 1) - \left(m + \frac{3}{2}\right) = -\frac{1}{2} < 0$, whereas
  $\sum_{r \in \mathcal{R}} \gamma^r \ge 0$ since $\gamma^r \in \{0, 1\}$, rendering `\eqref{c_9}`
  infeasible.
- **Counterexample and repair in Lean**:
  - Literal predicate: `Papers.arxiv_2412_03722.IsLiteralNonEssentialCountFeasible` and
    `Papers.arxiv_2412_03722.IsLiteralMaxPathFeasible` (`StochasticForest.lean`).
  - Compiling counterexample (`MaxPathModel.lean`): `threeTreeErrataForest` ($R = 3$ unit-weighted
    depth-$1$ trees, strict threshold margin $\varepsilon = 1/4 < 1/2$, interior complementary
    branch probabilities in $(0, 1)$, zero-effort baseline consistency; verified in
    `threeTreeErrataForest_standing_assumptions`) and `threeTreeErrataInput` ($x_0 = (3/4, 1/8)
    \in [0, 1]^2$, classified as `true` by $2$ of $3$ trees; verified in
    `threeTreeErrataInput_normalized_and_classifiesAs`). Theorem
    `not_isLiteralMaxPathFeasible_two_of_three` proves that no `MaxPathCandidate` with
    `cand.x = threeTreeErrataInput` satisfies `IsLiteralMaxPathFeasible`.
  - Repair: `Papers.arxiv_2412_03722.IsNonEssentialCountFeasible` replaces real $\frac{R}{2} + 1$
    by an integer required vote threshold `reqVotes : ℕ` (such as `strictMajorityVotes R =
    R / 2 + 1` or `weakMajorityVotes R = (R + 1) / 2` in $\mathbb{N}$). Theorem
    `exists_isMaxPathFeasible_two_of_three` proves feasibility at `reqVotes = strictMajorityVotes 3
    = 2`, and `reqVotes_le_card_essentialFavorableTrees` proves that at least `reqVotes` trees are
    essential favorable (`favorableTreeVote = 1 ∧ gamma = 0`).

---

### 2. Unfavorable Non-Essential Trees in `\eqref{c_10}` and $y^r = 1$ in `Min-path`

- **Source location**: `fs_arxiv.tex`, Section 3.1,
  lines 330 and 360 (`\eqref{c_10}`), and Section 3.2, line 411 (`Min-path`).
- **Source statement**: Section 3.1 (line 330) notes that a tree $r$ is non-essential either when
  it casts an extra favorable vote ($\gamma^r = 1$) or when its vote is for an undesired class
  ($\sum_{l' \in L_{k^*}^r} z_{l'}^r = 0$), and that $\theta_l^r$ on non-essential trees should be
  allowed to take value $1$; Section 3.2 (line 411) states for `Min-path` (`y^r \le \theta_l^r` for
  all $l \in \tau^r$) that *"in case $r$ is a non-essential tree $y^r$ takes value $1$."*
- **Note**: When tree $r$ routes $x$ to a leaf outside $L_{k^*}^r$,
  $\sum_{l' \in L_{k^*}^r} z_{l'}^r = 0$, so Constraint `\eqref{c_8}` (`fs_arxiv.tex:340`) forces
  $\gamma^r = 0$. In `Min-path` (`fs_arxiv.tex:402`), $y^r \le \theta_l^r$ holds for **every** leaf
  $l \in \tau^r$ of tree $r$. At any target-class leaf $l \in L_{k^*}^r$ of that unfavorable tree,
  the class-mismatch parameter satisfies $\phi_l^r = 0$, so literal Constraint `\eqref{c_10}`,
  $$\theta_l^r \le \prod_{t \in A(l)} \left(p_{lt}^r + \sum_{e=0}^E \beta_{te}^r (p_{lte}^r - p_{lt}^r)\right) + \gamma^r + \phi_l^r,$$
  forces $y^r \le \theta_l^r \le p_{\mathrm{path}}(l) < 1$ whenever the root-to-leaf path
  probability $p_{\mathrm{path}}(l)$ is strictly less than $1$. Consequently, $y^r$ cannot take
  value $1$ on an unfavorable non-essential tree with nontrivial split probabilities. (In
  `Max-path`, by contrast, only the single active leaf enters $\sum_l z_l^r \theta_l^r$, and on an
  unfavorable tree that active leaf has $\phi_l^r = 1$; see
  `IsRepairedMaxPathFeasible.activeTheta_isMaxPathFeasible`.)
- **Counterexample and repair in Lean**:
  - Literal predicates: `Papers.arxiv_2412_03722.IsThetaBoundFeasible` and
    `Papers.arxiv_2412_03722.IsMinPathFeasible` (`StochasticForest.lean`,
    `RobustFormulations.lean`).
  - Compiling counterexample (`MaxPathModel.lean`): Theorem `minPath_unfavorable_tree_y_lt_one`
    proves on `threeTreeErrataForest` and `threeTreeErrataInput` (even after repairing `\eqref{c_9}`
    with `reqVotes = 2`) that **every** candidate satisfying `IsMinPathFeasible` has `cand.y 2 < 1`
    on the unfavorable tree $r = 2$.
  - Repair: `Papers.arxiv_2412_03722.IsRepairedThetaBoundFeasible` adds the linear unfavorable-tree
    indicator $1 - \sum_{l' \in L_{k^*}^r} z_{l'}^r$ to the right-hand side of `\eqref{c_10}`,
    leaving essential favorable trees ($\gamma^r = 0$, $\sum_{l' \in L_{k^*}^r} z_{l'}^r = 1$)
    unchanged while allowing $\theta_l^r = 1$ across all leaves of unfavorable trees. Theorem
    `exists_repairedMinPath_unfavorable_tree_y_eq_one` constructs a repaired witness on
    `threeTreeErrataForest` attaining `candRep.y 2 = 1`, and theorems
    `y_eq_one_of_isOptimalRepairedMinPathProb_nonEssential` and
    `y_eq_one_of_isOptimalRepairedMinPathLog_nonEssential` (`MinPathModel.lean`) prove that at every
    positive-factor optimizer of the repaired `Min-path` problem, $y^r = 1$ holds on every
    non-essential tree $r$.

## Source & Attribution

- **Title**: *Optimal probabilistic feature shifts for reclassification in tree ensembles*
- **Author(s)**: Víctor Blanco, Alberto Japón, Justo Puerto, Peter Zhang
- **Copyright**: Copyright © 2024 Víctor Blanco, Alberto Japón, Justo Puerto, Peter Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.03722 (`arXiv:2412.03722v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**:
  - **Section 2 (`Defs.lean`, `DistanceRouting.lean`)**: Weighted univariate classification tree
    ensembles (`UnivariateTree`, `WeightedForest`) built on `BinaryDecisionTree` and
    `QueryDecisionTree`, breadth-first ancestor sets (`leftAncestors`, `rightAncestors`,
    `ancestors`), weighted majority voting (`ClassifiesAs`, `IsOptimalMinCostFS`, `\eqref{cf:0}`),
    the distance-based MINLP formulation (`IsDistanceFSFeasible`, `\eqref{c_1}`–`\eqref{c_4}`),
    exact equivalence with canonical routed-leaf indicators under positive threshold margin
    (`exists_isDistanceFSFeasible_iff`, `isOptimalDistanceFS_iff_canonical`), exact big-$M$
    linearization on $[0, 1]^J$ (`isDistanceFSFeasible_iff_isDistanceBigMFeasible`), and global
    optimality of aerobic effort in the Firefighter Academy tree example (`\label{fig:1}`,
    `firefighterOptimalCandidate_isOptimalMaxPathProb`,
    `firefighterOptimalCandidate_isOptimalMaxPathLog`,
    `firefighterMinPathCandidate_isOptimalMinPathProb`,
    `firefighterMinPathCandidate_isOptimalMinPathLog`).
  - **Section 3.1 (`StochasticForest.lean`, `MaxPathModel.lean`)**: Effort-bounded stochastic
    classification forests (`StochasticForest`), multiplicative and logarithmic `Max-path`
    objectives and optimizer equivalences (`maxPathLogObj_eq_log_maxPathProbObj`,
    `isOptimalMaxPathLog_iff_isOptimalMaxPathProb`), effort simplex and cross-tree feature
    consistency (`\eqref{c_5}`, `\eqref{c_6}`), the occurrence-normalized effort budget identity
    (`\eqref{c_7}`, `effortBudgetSum_eq_sum_usedFeatures`), essential favorable tree counting
    (`\eqref{c_8}`, `\eqref{c_9}`, `reqVotes_le_card_essentialFavorableTrees`), active-leaf
    $\theta$-projection (`activeTheta_isMaxPathFeasible`), and both literal and amended versions
    of Constraints `\eqref{c_9}` and `\eqref{c_10}` with compiling 3-tree counterexamples
    (see `## Formalization Notes`).
  - **Section 3.2 (`RobustFormulations.lean`, `MinPathModel.lean`, `KappaPathModel.lean`)**:
    Nonlinear and auxiliary-variable linearized worst-case (`Min-path`) formulations and exact
    optimizer equivalences (`isOptimalMinPathNonlinearProb_iff_toMinPathCandidate`,
    `isOptimalMinPathNonlinearLog_iff_toMinPathCandidate`, and repaired counterparts), `Min-path`
    $\le$ `Max-path` dominance (`minPathNonlinearProbObj_le_maxPathProbObj`), non-essential
    $y^r = 1$ tightening under repaired $\theta$-bounds
    (`y_eq_one_of_isOptimalRepairedMinPathProb_nonEssential`,
    `y_eq_one_of_isOptimalRepairedMinPathLog_nonEssential`), permutation characterization and
    canonical sorting (`leafAssignmentEquiv`, `sortingAlpha`) for the $k$-sum / CVaR-inspired
    $\kappa$-path model (`\eqref{sorting}`–`\eqref{threshold}`), $\kappa = 1$ recovery of
    `Min-path` (`kappaPathNonlinearProbObj_zero_eq_minPathNonlinearProbObj`), rank and threshold
    monotonicity, exact equivalence between nonlinear and linearized $\kappa$-path models via
    pigeonhole order-statistics dominance (`u_le_sortedPosProb_reSortedNonlinear`,
    `isOptimalKappaPathNonlinearLog_iff_toLinearCandidate`,
    `isOptimalRepairedKappaPathNonlinearLog_iff_toLinearCandidate`), and a joint 3-tree depth-2
    inhabitation witness (`robustWitness_joint`).
  - **Section 4 (`PerturbationLaws.lean`, `ImmutableFeatures.lean`, `ImportanceRanking.lean`)**:
    Continuous symmetric Bernoulli($0.5$)-sign uniform perturbation mixtures
    (`continuousBaseMeasure_eq_bernoulliSignMixture`) and favorable $U[0, 1.5\sigma]$ shift
    measures (`continuousPosEffortMeasure`, `continuousNegEffortMeasure`), binary Bernoulli switch
    and $\max(1 - p, 0.2)$ effort shift measures (`binaryBaseMeasure`, `binaryEffortMeasure`),
    favorable-effort probability dominance (`continuousBase_rightProb_le_posEffort_rightProb`,
    `continuousBase_leftProb_le_negEffort_leftProb`, `binaryBase_beneficialProb_le_effort`),
    frequentist Monte Carlo branch-probability estimators (`\label{fig:3}`,
    `empiricalRightBranchProb`, `empiricalLeftBranchProb`), immutable-feature effort-zeroing
    invariance across all `Max-path`, `Min-path`, and $\kappa$-path models (`\label{tab:1}`,
    `IsImmutableFeature`, `zeroFeatureBeta`), sample-wide effort importance counts
    (`sampleEffortImportanceCount`), deterministic $\pm 1.5\sigma$ extremal shifts, and
    order-preservation of feasible-to-change baseline normalization (`\label{tab:2}`, `normalizedReclassificationRate_le_iff`,
    `normalizedReclassificationRate_lt_iff`).
- **Empirical / numerical boundary**: The computational case-study executions in Section 4
  (`scikit-learn` Random Forest fitting on the external survey dataset, 300-second MINLP solver
  runs, and the simulated benchmark percentages plotted/tabulated in Figures 2 and 4 and Tables 2
  and 4) are empirical computations rather than mathematical theorems and are outside formal proof
  scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2412_03722.lean` | Top-level umbrella re-exporting `Papers.arxiv_2412_03722`. |
| `Papers/arxiv_2412_03722/Defs.lean` | Breadth-first ancestors, `UnivariateTree`, `WeightedForest`, majority voting, and distance-based MINLP / big-$M$ formulations (`\label{sec:2}`, `\eqref{cf:0}`, `\eqref{c_1}`–`\eqref{c_4}`). |
| `Papers/arxiv_2412_03722/StochasticForest.lean` | `StochasticForest`, branch/path probabilities, and literal, integer-threshold, and repaired `Max-path` formulations (`\label{sec:3}`, `\eqref{c_5}`–`\eqref{c_10}`). |
| `Papers/arxiv_2412_03722/RobustFormulations.lean` | Nonlinear and linearized `Min-path` and $\kappa$-path candidate structures, constraints, and optimality predicates (`\label{sorting}`–`\label{threshold}`). |
| `Papers/arxiv_2412_03722/DistanceRouting.lean` | Ancestor-routing characterization, MINLP leaf-routing uniqueness, big-$M$ equivalence, and the Firefighter Academy tree. |
| `Papers/arxiv_2412_03722/MaxPathModel.lean` | Logarithmic/multiplicative `Max-path` equivalence, occurrence-normalized budget identity (`\eqref{c_7}`), essential tree bounds, `activeTheta`, and Section 3.1 discrepancy counterexamples. |
| `Papers/arxiv_2412_03722/MinPathModel.lean` | Nonlinear-to-linearized `Min-path` equivalence, `Min-path` $\le$ `Max-path` dominance, non-essential $y^r = 1$ tightening, and Firefighter Academy `Min-path` optimality. |
| `Papers/arxiv_2412_03722/KappaPathModel.lean` | Leaf-rank bijections, canonical sorting (`sortingAlpha`), $\kappa = 1$ `Min-path` recovery, pigeonhole linearization equivalence, and 3-tree non-vacuity witness. |
| `Papers/arxiv_2412_03722/PerturbationLaws.lean` | Continuous and binary perturbation `Measure` laws, favorable-effort dominance, and Monte Carlo empirical branch estimators. |
| `Papers/arxiv_2412_03722/ImmutableFeatures.lean` | `IsImmutableFeature`, `zeroFeatureBeta`, and effort-zeroing invariance across all stochastic feature-shift formulations. |
| `Papers/arxiv_2412_03722/ImportanceRanking.lean` | `UsesEffortOnFeature`, `sampleEffortImportanceCount`, extremal $\pm 1.5\sigma$ shifts, `normalizedReclassificationRate`, and 3-tree witness. |
