# Learning Optimal Objective Values for MILP (`arXiv:2411.18321`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of the mathematical models, Branch-and-Bound
invariants, phase-transition classifiers, bipartite Graph Neural Network (GNN) architecture,
dynamic solver features, and evaluation metrics from *Learning Optimal Objective Values for MILP*
by Lara Scavuzzo, Karen Aardal, and Neil Yorke-Smith (`arXiv:2411.18321`).

## Formalization Notes

- **Paper**: Lara Scavuzzo, Karen Aardal, and Neil Yorke-Smith, *Learning Optimal Objective Values for MILP*, `arXiv:2411.18321` (2024), https://arxiv.org/abs/2411.18321.

### 1. Open-Node Lower Bound $\underline{z}(t) := \min_{i \in O_t} z^{\mathrm{LP}}_i \le z^*$ During Phase 3 (Proving)

- **Source location**: Section 2 (*Background*, paragraph *Solving Mixed Integer Linear Programs*, `background.tex`, lines 19–26, in `arXiv:2411.18321`).
- **Source statement**: After partitioning the search tree $T_t$ at time $t$ into inner nodes $I_t$ (processed and branched), leaf nodes $L_t$ ("nodes that have been processed and resulted in pruning or in an integer feasible solution"), and open nodes $O_t$ ("nodes that have not been processed yet"), line 26 defines
  $$\underline{z}(t) := \min_{i \in O_t} \{ z^{\mathrm{LP}}_i \}$$
  and states that "necessarily $\underline{z}(t) \le z^*$."
- **Note**: Because processed nodes that yield an integer feasible solution are placed into $L_t$ rather than remaining in $O_t$, once every optimal solution has been discovered at a processed leaf in $L_t$ (so the solver has entered Phase 3, *Proving*, with incumbent $\bar{z}(t) = z^*$), all remaining open nodes $i \in O_t$ can have LP relaxation optima strictly greater than $z^*$, giving $\underline{z}(t) > z^*$. Consider the feasible rational MILP
  $$\min \; x_0 + 2 x_1 \quad \text{s.t.} \quad 2 x_0 + x_1 \ge 1,\quad -2 x_0 + x_1 \ge -1,\quad x_0 \in \mathbb{Z}_{\ge 0},\quad x_1 \ge 0.$$
  Its root LP relaxation has unique optimal solution $(1/2, 0)$ with $z^{\mathrm{LP}} = 1/2$, which is fractional in $x_0$. Branching on $x_0 \le 0$ (left child) versus $x_0 \ge 1$ (right child):
  - The left child has exact LP optimal solution $(0, 1)$ with $z^{\mathrm{LP}}_{\text{left}} = 2$, which is MILP-feasible and globally MILP-optimal ($z^* = 2$). Processing the left child places it in $L_t$ and updates the incumbent to $\bar{z}(t) = 2$.
  - The right child remains unprocessed in $O_t$, and its exact LP optimal solution is $(1, 1)$ with $z^{\mathrm{LP}}_{\text{right}} = 3$.
  At this point $O_t = \{\text{right}\}$ is nonempty, yet $\underline{z}(t) = \min_{i \in O_t} z^{\mathrm{LP}}_i = 3 > 2 = z^*$.
- **Lean counterexample and sharp amended statements** (`Papers/arxiv-2411.18321/BranchAndBound.lean`):
  - **Counterexample**: `Papers.arxiv_2411_18321.exists_proving_phase_openLowerBound_gt_optVal` constructs the above feasible $2 \times 2$ rational MILP (with nonempty integer and continuous variable sets), verifies `IsVarSplit`, `IsSoundBbSnapshot`, exact `IsLeast` LP relaxation attainment at every node, `T.openNodes.Nonempty`, and `classifyPhase P.optVal (some (P.objective xOpt)) = .proving`, and proves `P.optVal < T.openLowerBound`.
  - **Amended open-node bound in Phases 1–2**: `Papers.arxiv_2411_18321.IsSoundBbSnapshot.openLowerBound_le_optVal_of_not_proving` proves that whenever the solver has not yet entered `.proving` (`classifyPhase P.optVal (incumbent.map P.objective) ≠ .proving`, i.e., throughout Phase 1 and Phase 2), `T.openNodes` is necessarily nonempty and `T.openLowerBound ≤ P.optVal` holds unconditionally (and similarly `openLowerBound_le_optVal_of_leafNodes_empty` when $L_t = \emptyset$).
  - **Unconditional global dual bound across all phases**: `Papers.arxiv_2411_18321.IsSoundBbSnapshot.dualBound_le_optVal` proves that taking the minimum with the current incumbent value, `T.dualBound (incumbent.map P.objective) = min (\bar{z}(t), \min_{i \in O_t} z^{\mathrm{LP}}_i)` (matching solver dual-bound conventions when $O_t$ may exclude processed integer leaves or become empty at termination), satisfies `T.dualBound (incumbent.map P.objective) ≤ P.optVal` across all three solving phases.

## Source & Attribution

- **Title**: *Learning optimal objective values for MILP*
- **Author(s)**: Lara Scavuzzo, Karen Aardal, Neil Yorke-Smith
- **Copyright**: Copyright © 2024 Lara Scavuzzo, Karen Aardal, Neil Yorke-Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.18321 (`arXiv:2411.18321v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All formalizable mathematical definitions, algorithmic invariants, classifier constructions, and
structural properties across Sections 2–5 of `arXiv:2411.18321` are proved in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external
megatheorems, and zero open-conjecture hypotheses:

- **Mixed Integer Linear Programming and LP relaxations (Section 2)**: Inequality-form rational
  MILPs (`MilpInstance`), variable index partitions $(\mathcal{I}, \mathcal{C})$, root and node LP
  relaxations (`IsLpFeasible`, `IsLpOptimal`, `rootLpVal`), MILP feasibility and optimality
  (`IsMilpFeasible`, `IsMilpOptimal`, `optVal`), LP relaxation lower bounds $z^{\mathrm{LP}} \le z^*$,
  incumbent upper bounds $z^* \le \bar{z}(t)$, strong LP duality attainment, and rational
  polyhedrality of root and subproblem LP feasible regions.
- **Branch-and-Bound trees, bounds, and solving phases (Section 2 & Section 5.1)**: Binary B&B
  search trees (`BbTree`) partitioned into inner nodes $I_t$, leaf nodes $L_t$, and open nodes
  $O_t$ (`T_t = I_t \sqcup L_t \sqcup O_t`, $|L_t| + |O_t| = |I_t| + 1$), single-variable integer
  disjunctions (`IsVarSplit`), bound-based node pruning (`CanPruneByBound`), sound B&B snapshots
  (`IsSoundBbSnapshot`), global dual bounds (`dualBound`) and Phase 1–2 open-node lower bounds
  (`openLowerBound`), Berthold–Hendel–Philipp three-phase (`SolvingPhase`) and 5%-refined
  four-phase (`DetailedPhase`) classifications, monotone phase progression, and termination
  certificates for optimality and infeasibility.
- **Berthold–Hendel–Philipp phase-transition criteria (Section 3)**: Formalization of the minimum
  open-node SCIP estimate $\hat{c}^{\min}(t)$, the best-estimate classifier $C^{\mathrm{est}}$,
  the depth-relative rank-1 open-node set $R^1(t)$ (`rankOneOpenNodes`), and the rank-1 classifier
  $C^{\mathrm{rank\text{-}1}}$, including binary range, temporal persistence once triggered, and a
  concrete sound B&B trajectory demonstrating premature positive transitions during Phase 2.
- **Bipartite MILP GNN and objective regression targets (Section 4.1)**: Gasse et al. bipartite
  constraint–variable graph representation $X_G = (\boldsymbol{C}, \boldsymbol{V}, \boldsymbol{A})$
  (`BipartiteMilpGraph`, `MilpInstance.toBipartiteGraph`), two-half-convolution message-passing GNN
  with feedforward ReLU embedding and output networks (`BipartiteGnnArch`, `BipartiteGnnParams`,
  `gnnEval`), sparsity/neighborhood-sum equivalence, permutation invariance under constraint and
  variable relabelings, and regression targets $\Theta_1 = z^*$, $\Theta_2 = z^* / z^{\mathrm{LP}}$,
  and $\Theta_3 = z^* - z^{\mathrm{LP}}$ with exact objective-space error identities.
- **Static and dynamic phase-transition classifiers (Section 4.2)**: Static confidence-parameterized
  GNN classifier $C^{\mathrm{GNN}}_\epsilon$ (`gnnClassifier`, monotone in $\epsilon$, antitone in
  $\bar{z}$, with monotone false-positive vs. false-negative tradeoff), the five dynamic solver
  metrics $X_D = (g(t), \omega(t), \mu(t), \tau(t), \rho(t))$ — SCIP optimality gap `scipGap` in
  $[0, 1]$, Kilby et al. dyadic tree weight `BbTree.treeWeight` satisfying the Kraft–McMillan
  identity $\sum_{v \in L_t} 2^{-d(v)} + \sum_{v \in O_t} 2^{-d(v)} = 1$ and $\omega(t) = 1 \iff
  O_t = \emptyset$, permutation-invariant open-node median gap `medianGap`, translation-invariant
  least-squares open-node trend `openNodeTrend`, and GNN prediction ratio `gnnPredictionRatio` —
  and the logistic regression classifier $C^D$ (`dynamicLogisticProb`, `dynamicClassifier`).
- **Evaluation metrics and majority baseline (Section 5)**: Mean percentage relative error
  (`meanPctRelError`), sample evaluation fractions satisfying $\mathrm{Correct} + \mathrm{FP} +
  \mathrm{FN} = 1$, majority-class baseline accuracy $\ge 1/2$ and zero-error-side dichotomy, and
  an end-to-end concrete MILP/GNN/B&B witness (`exists_concrete_milp_gnn_dynamic_witness`).
  Empirical solver runtimes and learned neural network test-set tables from `SCIP v8.0` benchmark
  simulations in Section 5 are experimental measurements rather than mathematical propositions.

See `## Formalization Notes` for a statement note regarding the open-node lower bound $\underline{z}(t) \le z^*$
in Section 2 (`background.tex`, line 26) once an optimal incumbent has been processed into $L_t$
during Phase 3.

## Section-to-Module Mapping

| Paper Section | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| §2 Background (MILP formulation, B&B trees, and solving phases) | `Papers/arxiv-2411.18321/Defs.lean`, `Papers/arxiv-2411.18321/BranchAndBound.lean` | `MilpInstance`, `BbTree`, `CanPruneByBound`, `IsSoundBbSnapshot`, `SolvingPhase`, `MilpInstance.rootLpVal_le_optVal`, `BbTree.innerNodes_union_leafNodes_union_openNodes`, `IsSoundBbSnapshot.dualBound_le_optVal`, `IsSoundBbSnapshot.openLowerBound_le_optVal_of_not_proving`, `exists_proving_phase_openLowerBound_gt_optVal`, `IsSoundBbSnapshot.isMilpOptimal_of_openNodes_empty` |
| §3 Related Work (Berthold–Hendel–Philipp best-estimate and rank-1 classifiers) | `Papers/arxiv-2411.18321/Defs.lean`, `Papers/arxiv-2411.18321/BranchAndBound.lean` | `BbTree.minOpenEstimate`, `bestEstimateClassifier`, `BbTree.rankOneOpenNodes`, `rankOneClassifier`, `bestEstimateClassifier_mono`, `rankOneClassifier_mono`, `exists_premature_berthold_classifiers_in_improvement` |
| §4.1 Optimal Value Prediction (Bipartite MILP graph, GNN, and regression targets) | `Papers/arxiv-2411.18321/Defs.lean`, `Papers/arxiv-2411.18321/Prediction.lean` | `BipartiteMilpGraph`, `BipartiteGnnArch`, `BipartiteGnnParams`, `BipartiteGnnParams.gnnEval`, `targetDirect`, `targetRatio`, `targetShift`, `firstHalfConv_toBipartiteGraph_eq_sum_neighbors`, `secondHalfConv_toBipartiteGraph_eq_sum_neighbors`, `gnnEval_submatrix`, `relError_reconstructRatio`, `abs_sub_reconstructShift` |
| §4.2 Prediction of Phase Transition (Static GNN classifier and dynamic solver metrics) | `Papers/arxiv-2411.18321/Defs.lean`, `Papers/arxiv-2411.18321/Prediction.lean` | `gnnClassifier`, `scipGap`, `BbTree.treeWeight`, `BbTree.openNodeMedian`, `medianGap`, `openNodeTrend`, `gnnPredictionRatio`, `DynamicFeatures`, `dynamicLogisticProb`, `dynamicClassifier`, `gnnClassifier_mono_eps`, `falsePositiveFraction_gnnClassifier_mono_eps`, `BbTree.treeWeight_add_openNodes_sum_eq_one`, `scipGap_mem_Icc`, `openNodeTrend_linear`, `log_odds_dynamicLogisticProb` |
| §5 Computational Results (Refined solving phases, relative error, and evaluation metrics) | `Papers/arxiv-2411.18321/Defs.lean`, `Papers/arxiv-2411.18321/BranchAndBound.lean`, `Papers/arxiv-2411.18321/Prediction.lean` | `DetailedPhase`, `classifyDetailedPhase`, `meanPctRelError`, `correctFraction`, `falsePositiveFraction`, `falseNegativeFraction`, `majorityClassifier`, `meanPctRelError_eq_zero_iff`, `correctFraction_add_falsePositiveFraction_add_falseNegativeFraction`, `half_le_correctFraction_majorityClassifier`, `exists_concrete_milp_gnn_dynamic_witness` |
