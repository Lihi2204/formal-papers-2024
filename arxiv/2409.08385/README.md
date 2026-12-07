# A Successive Refinement Algorithm for Tri-Level Stochastic Defender-Attacker Problems with Decision-Dependent Probability Distributions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following statement and formulation discrepancies were observed in Samuel Affar and Hugh Medal,
*A Successive Refinement Algorithm for Tri-Level Stochastic Defender-Attacker Problems with
Decision-Dependent Probability Distributions* (`arXiv:2409.08385v1`,
`main.tex`):

1. **Concave refinement inequality direction in Proposition 1, Lemma 1 equation `(5)`, and
   Corollary 2 equations `(7)`–`(8)` (`main.tex:281, 308, 338–340`)**:
   - *Source location*: Section 4, Proposition 1 (line 281), Lemma 1 (equation `(5)`, line 308),
     and Corollary 2 (equations `(7)`–`(8)`, lines 338–340) in `arXiv:2409.08385v1`.
   - *Discrepancy*: When partition $\Phi$ is a refinement of $\Phi'$, Jensen's inequality for a
     concave function $\tilde{Q}$ makes the partition upper bound non-increasing under refinement:
     $\mathbb{E}[\tilde{Q}(\xi)] \le \bar{\mathcal{Q}}(\Phi) \le \bar{\mathcal{Q}}(\Phi')$.
     Line 281 of Proposition 1 and equation `(5)` of Lemma 1 print the opposite order
     ($\sum_{\Delta \in \Phi'} P^\Delta \tilde{Q}(\bar{\xi}^\Delta) \le
     \sum_{\Delta \in \Phi} P^\Delta \tilde{Q}(\bar{\xi}^\Delta)$ and
     $\bar{\mathcal{Q}}(\hat{x}, \hat{v}; \Phi') \le \bar{\mathcal{Q}}(\hat{x}, \hat{v}; \Phi)$),
     and equations `(7)`–`(8)` of Corollary 2 ("Monontic Upper Bound on Attacker's Optimal
     Objective Value") print $\ge$ signs and $\underline{\zeta}$ in place of
     $\zeta(\hat{x})^* \le \bar{\zeta}(\hat{x}; \Phi) \le \bar{\zeta}(\hat{x}; \Phi')$.
   - *Lean counterexample & amended statements (`StructuralProperties.lean`)*:
     `Papers.arxiv_2409_08385.exists_concave_refinement_direction_counterexample` constructs a `TriLevelGame`
     on $\Xi = \{0, 2\}$ with uniform probabilities $1/2$, convex recourse $Q(t) = 0$, concave
     equivalent $\tilde{Q}(t) = 1 - (t - 1)^2$, and strict refinement
     $\Phi = \{\{0\}, \{2\}\} < \Phi' = \{\{0, 2\}\}$, where
     $\bar{\mathcal{Q}}(\Phi) = 0 < 1 = \bar{\mathcal{Q}}(\Phi')$ and
     $\zeta^* = 0 = \bar{\zeta}(\Phi) < 1 = \bar{\zeta}(\Phi')$. The sharp inequalities are proved
     in `Papers.arxiv_2409_08385.proposition1_concave`, `Papers.arxiv_2409_08385.lemma1_upper_bounds`, and
     `Papers.arxiv_2409_08385.corollary2_attacker_monotone_bound`.

2. **Penalty recourse formula in Section 5.1 equation `(17)` (`main.tex:424–431`)**:
   - *Source location*: Section 5.1, formulation `(17)` (lines 424–431) in `arXiv:2409.08385v1`.
   - *Discrepancy*: For a minimization recourse problem with binary component availability
     $\xi \in \{0, 1\}^n$ and variable upper bounds $0 \le y_j \le u_j \xi_j$, Cormican, Morton,
     and Wood (1998) penalize flow on failed components ($\xi_j = 0$) via
     $q^\top y + \sum_j M_j (1 - \xi_j) y_j$ over $0 \le y \le u$, $A y = b$ (matching the max-flow
     specialization in Section 8.1 equation `(26)` after negating the maximization objective).
     Equation `(17a)` instead prints $q^\top y + y M \xi$, which adds $M_j y_j$ when $\xi_j = 1$
     rather than when $\xi_j = 0$, so $\tilde{Q}(\xi)$ need not agree with $Q(\xi)$ on $\Xi$.
   - *Lean counterexample & amended statement (`ProblemModel.lean`)*:
     `Papers.arxiv_2409_08385.exists_literal_penalty_recourse_discrepancy` exhibits a 1-component
     `RecourseLP` ($\min \{ -y_0 : y_0 \in [0, 1],\, y_0 \le \xi_0 \}$ with $M_0 = 1$ at
     $\xi_0 = 1$) for which `lpRecourse = -1` and `lpBinaryPenaltyRecourse = -1`, whereas
     $\min_{y_0 \in [0, 1]} (-y_0 + \xi_0 y_0) = 0 \neq -1$. Exact concave equivalence for
     `lpBinaryPenaltyRecourse` is proved in `Papers.arxiv_2409_08385.concaveOn_lpBinaryPenaltyRecourse` and
     `Papers.arxiv_2409_08385.lpBinaryPenaltyRecourse_eq_lpRecourse_of_binary`.

3. **Dual recourse constraints and Benders leaf-cut signs in Sections 5 and 6 (`main.tex:393–396,
   476–481, 502–507`)**:
   - *Source location*: Section 5 equation `(14)` (lines 393–396), Section 6 equation `(19)`
     (line 480), and Section 6 equation `(20d)` (line 506) in `arXiv:2409.08385v1`.
   - *Discrepancy*:
     - For the minimization LP $\min \{ q^\top y : y \ge 0,\, A y = b,\, y \le U(\xi) \}$ with dual
       multipliers $\alpha$ and $\beta \ge 0$, the dual problem is
       $\max \{ b^\top \alpha - \beta^\top U(\xi) : A^\top \alpha - \beta \le q,\ \beta \ge 0 \}$.
       Equation `(14)` omits $\beta$ in the dual constraint ($A^\top \alpha + \bar{\xi} \ge q$) and
       writes $+ d^\top \bar{\xi}$ in the objective, and equation `(20d)` writes
       $+ ((\hat{\beta}_k d_k))^\top \bar{\xi}$ instead of subtracting $\hat{\beta}^\top U(\bar{\xi})$.
     - For the penalized recourse dual in equation `(19d)`, maximizing $b^\top \alpha$ over
       $y \ge 0$ requires $A^\top \alpha \le q + M \odot (1 - \bar{\xi})$ rather than
       $A^\top \alpha \ge q + M \bar{\xi}$, and when the domain carries explicit box upper bounds
       $Y = [0, u]$ (`domain ⊆ [0, cap]`), dual feasibility additionally requires box dual
       multipliers $\beta \ge 0$ subtracting $u^\top \beta$ from the dual objective
       ($A^\top \alpha - \beta \le q + M \odot (1 - \bar{\xi})$); without $\beta$, `(19d)` is
       infeasible on `seriesFlowRecourseLP` at $\xi = (1, 1)$.
   - *Lean counterexamples & amended statements (`Algorithm.lean`, `SeriesGame.lean`)*:
     `Papers.arxiv_2409_08385.exists_literal_attacker_dual_discrepancy`,
     `Papers.arxiv_2409_08385.exists_benders_cut_plus_sign_counterexample`,
     `Papers.arxiv_2409_08385.exists_attacker_penalty_dual_sign_counterexample`, and
     `Papers.arxiv_2409_08385.exists_attacker_penalty_dual_needs_box_multipliers` construct `RecourseLP`
     instances refuting the literal `(14)` dual expression, reversed signs, and omitted box
     multipliers, while `Papers.arxiv_2409_08385.attackerCellDual_weak_duality`,
     `Papers.arxiv_2409_08385.bendersLeafCut_valid`, `Papers.arxiv_2409_08385.attackerPenaltyDual_weak_duality`,
     `Papers.arxiv_2409_08385.treeAttackerDualFeasible.le_partitionUpperBound`,
     `Papers.arxiv_2409_08385.seriesFirstArcTree_attackerDualFeasible`, and
     `Papers.arxiv_2409_08385.treeDefenderBendersFeasible.treeEpiEval_le_partitionLowerBound` prove the
     amended formulations and non-vacuous intended-domain inhabitation.

4. **Conditional tree probability and dualized max-flow tree formulations in Section 8.1 equations
   `(28)`–`(29)` (`main.tex:710, 728–748`)**:
   - *Source location*: Section 8.1, line 710, the definition of $P^{\lambda',\lambda}$ at line 728,
     and formulations `(28)` (lines 730–739) and `(29)` (lines 743–748) in `arXiv:2409.08385v1`.
   - *Discrepancy*:
     - At line 728, $P^{\lambda',\lambda}$ is written as the unconditional full product over all
       arcs fixed at child $\lambda'$ ($1(\lambda')$ and $0(\lambda')$) rather than conditioning on
       the parent cell $\lambda$ ($P(\Delta^{\lambda'} \mid \Delta^\lambda)$), which disagrees with
       conditional tree transitions whenever $\lambda$ is not the root (depth $\ge 2$).
     - In `(28)` (attacker's minimization of expected max-flow), constraints `(28b)`–`(28c)` write
       $\ge \theta_\lambda$ instead of $\le \theta_\lambda$ under `\min \theta_0` (allowing
       $\theta_0 = -\infty$), and `(28c)` (line 733) quantifies over internal nodes
       $\mathcal{N}(\Phi) \setminus \mathcal{L}(\Phi)$ rather than leaf nodes $\mathcal{L}(\Phi)$
       while summing unweighted $u_k \beta_k^\lambda$ only over $k \in 1(\lambda)$ and omitting
       unfixed arcs $k \in I \setminus F(\lambda)$ (and any arc with $\beta_k^\lambda > 0$).
     - In `(28d)` (line 734), the unfixed-arc penalty term writes
       $1 - \sum_{\ell,\ell'} f_k(0; \ell, \ell') \hat{x}_{k\ell} v_{k\ell'}$ instead of
       $1 - \sum_{\ell,\ell'} f_k(1; \ell, \ell') \hat{x}_{k\ell} v_{k\ell'}$ (since
       $\bar{\xi}_k^\lambda$ is the survival probability $f_k(1; \cdot)$, not the failure
       probability $f_k(0; \cdot)$).
     - Line 710 states `"because the attacker's problem is maximization"` whereas in maximum-flow
       interdiction the attacker minimizes expected max flow (`\begin{mini!}` in `(28)`) and the
       defender maximizes post-interdiction expected max flow. Formulation `(29)` writes
       `\begin{mini!}` instead of `\begin{maxi!}`, reverses the epigraph inequalities `(29b)`–`(29d)`
       from $\le$ to $\ge$, and in `(29d)` (line 747) sums $u_k \hat{\beta}_k^{\lambda\kappa}$ only
       over $k \in 1(\lambda)$ while omitting the capacity-scaled contributions
       $u_k \bar{\xi}_k^\lambda(x, v^\kappa) \hat{\beta}_k^{\lambda\kappa}$ on unfixed arcs
       $k \in I \setminus F(\lambda)$ (note fixed-$0$ arcs contribute $0$ because $\bar{\xi}_k^\lambda = 0$).
   - *Lean counterexamples & amended statements (`MaxFlowExample.lean`, `SeriesNetwork.lean`, `SeriesGame.lean`)*:
     `Papers.arxiv_2409_08385.exists_maxFlowDual_unfixed_omission_counterexample`,
     `Papers.arxiv_2409_08385.exists_maxFlowDual_complement_prob_counterexample`,
     `Papers.arxiv_2409_08385.exists_maxFlowDual_reversed_epigraph_counterexample`,
     `Papers.arxiv_2409_08385.exists_maxFlowStandardDual_unfixed_omission_counterexample`,
     `Papers.arxiv_2409_08385.exists_maxFlowDefender_reversed_sense_counterexample`, and
     `Papers.arxiv_2409_08385.exists_unconditional_tree_prob_depth2_counterexample` construct concrete
     counterexamples on `SeriesPathHom` and depth-2 binary trees refuting each discrepancy. The
     repaired dual and tree bounds are proved in `Papers.arxiv_2409_08385.maxFlowDual_weak_duality`,
     `Papers.arxiv_2409_08385.treeMaxFlowAttackerFeasible.expectedMaxFlow_ge`,
     `Papers.arxiv_2409_08385.maxFlowStandardDual_weak_duality`,
     `Papers.arxiv_2409_08385.treeMaxFlowDefenderFeasible.partitionBound_maxFlow_le_treeEpiEval`, and
     `Papers.arxiv_2409_08385.treeMaxFlowDefenderFeasible.le_partitionBound_maxFlow`.

5. **Restricted attacker set in Proposition 2 equation `(12)` (`main.tex:368`)**:
   - *Source location*: Section 4, Proposition 2 equation `(12)` (line 368) in `arXiv:2409.08385v1`.
   - *Discrepancy*: The middle expression of `(12)` writes
     $\min_{x \in X} \max_{v \in V} \sum_{\Delta \in \Xi} P^\Delta(x, v) Q(\bar{\xi}^\Delta(x, v))$
     (maximizing over the full attacker set $V$) even though the left and right sides equal
     $z(\bar{V})^*$ and $\underline{z}(\bar{V}; \Xi)$ over a restricted subset
     $\bar{V} \subseteq V$.
   - *Lean counterexample & amended statement (`StructuralProperties.lean`)*:
     `Papers.arxiv_2409_08385.exists_proposition2_full_attacker_tight_counterexample` constructs a two-action
     `TriLevelGame` with $\bar{V} = \{\mathrm{false}\} \subsetneq V$ where
     `dadRestrictedValue G Vbar = 0 = dadPartitionLowerBound G Vbar ⊥`, whereas
     `dadPartitionLowerBound G G.attackerSet ⊥ = 2`. The amended equality for $\bar{V}$ is proved
     in `Papers.arxiv_2409_08385.proposition2_defender_tight`.

6. **Binary level-selection normalization in Section 8.1 (`main.tex:688–689`)**:
   - *Source location*: Section 8.1, definitions of $X$ and $V$ (lines 688–689) in `arXiv:2409.08385v1`.
   - *Discrepancy*: Lines 688–689 write $\sum_{\ell=0}^L x_{k\ell} \le 1$ and
     $\sum_{\ell=0}^L v_{k\ell'} \le 1$ (with an additional index typo summing over
     $\ell = 0, \dots, L$ instead of $\ell' = 0, \dots, L'$), whereas
     the product distribution formula `(25)` (`main.tex:705`) requires exactly one allocation level
     selected per arc ($\sum_{\ell=0}^L x_{k\ell} = 1$, matching Section 6.1.1 at line 533). If
     $x_k = 0$ is permitted, every term in $\sum_{\ell, \ell'} f_k(a; \ell, \ell') x_{k\ell} v_{k\ell'}$
     vanishes and `(25)` sums to $0 \neq 1$.
   - *Lean counterexample & amended definition (`Defs.lean`, `SeriesGame.lean`)*:
     `Papers.arxiv_2409_08385.exists_binary_selection_le_one_not_prob_counterexample` proves that `x0 = 0`
     satisfies the binary, $\le 1$, and budget inequalities yet
     `¬ IsFiniteProbDist binarySquareSupport (seriesProductProb x0 (singleArcLevelSel 0))`.
     `Papers.arxiv_2409_08385.IsBinarySelectionFeasible` enforces $\sum_{\ell} x_{k\ell} = 1$.

7. **Flow-conservation sign convention in Section 8.1 equations `(24b)`, `(26b)`, and `(27b)`
   (`main.tex:677–686, 715, 724`)**:
   - *Source location*: Section 8.1, definitions of $A_i^+/A_i^-$ and $\delta(i)$ alongside
     constraints `(24b)` (lines 681, 685), `(26b)` (line 715), and `(27b)` (line 724) in
     `arXiv:2409.08385v1`.
   - *Discrepancy*: Line 677 defines $A_i^+$ as the forward star (outgoing arcs from $i$) and $A_i^-$
     as the reverse star (incoming arcs into $i$), yet writes
     $\sum_{k \in A_i^+} y_k - \sum_{k \in A_i^-} y_k = \delta(i)$ with $\delta(s) = -y_{ts}$ and
     $\delta(t) = y_{ts}$ (corresponding to inflow minus outflow rather than outflow minus inflow).
     On any $s$–$t$ directed acyclic network with $A_s^- = \emptyset$ and $y_k \ge 0$, the literal
     equation forces $-y_{ts} \ge 0$ (i.e., $y_{ts} \le 0$ instead of positive $s$-to-$t$ flow,
     contrary to the $s$-to-$t$ orientation used in the dual `(28d)`–`(28h)` where $\alpha_s = 0$
     and $\alpha_t = 1$).
   - *Lean witness & repaired formalization (`MaxFlowExample.lean`, `SeriesNetwork.lean`)*:
     `Papers.arxiv_2409_08385.exists_maxFlow_flowConservation_sign_counterexample` proves on `SeriesPathHom`
     that any nonnegative assignment satisfying `outflow(0) - inflow(0) = -y_ts` has `y_ts ≤ 0`,
     whereas `0 < maxFlowRecourse seriesCap 0 2 (fun _ ↦ 1) = 2`. `TauCeti.Flow` enforces
     `inflow(i) - outflow(i) = δ(i)` (`excessAt f t = y_ts ≥ 0`).

## Source & Attribution

- **Title**: A Successive Refinement Algorithm for Tri-Level Stochastic Defender-Attacker Problems with Decision-Dependent Probability Distributions
- **Authors**: Samuel Affar, Hugh Medal
- **Source**: arXiv preprint `arXiv:2409.08385` (`arXiv:2409.08385v1`), <https://arxiv.org/abs/2409.08385>
- **Copyright**: Copyright © 2024 Samuel Affar, Hugh Medal (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (<https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind (see Section 5, *Disclaimer of Warranties and Limitation of Liability*, of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2409_08385/*.lean`) and the accompanying `README.md` files are an AI-generated mathematical formalization adapted from `arXiv:2409.08385v1` (`main.tex`).
- **Non-Endorsement**: No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, custom axioms, megatheorems, or open-conjecture assumptions:

- **Formalized scope**:
  - **Core definitions, recourse convexity, and component parameterizations (`Defs.lean`, `ProblemModel.lean`)**: Tri-level defender-attacker-operator minimax game `(1)` (`TriLevelGame`), parametric linear programming recourse `(2)` (`RecourseLP`, `lpRecourse`) and convexity via infimal projection (`convexOn_lpRecourse`), Section 5.1 Lagrangian lower-bound relaxation (`lpPenaltyRecourse`, `concaveOn_lpPenaltyRecourse`) and Cormican–Morton–Wood binary-availability concave equivalent (`lpBinaryPenaltyRecourse`, `concaveOn_lpBinaryPenaltyRecourse`, `lpBinaryPenaltyRecourse_eq_lpRecourse_of_binary`), independent component product probabilities (`IsProductDist`, `sum_pi_prod_eq_prod_sum`, `isFiniteProbDist_of_isProductDist`), and binary level-selection encoding with exact McCormick linearization (`IsBinarySelectionFeasible`, `binaryLevelProb`, `mccormick_exact_on_binary`).
  - **Structural partition-refinement properties (`StructuralProperties.lean`)**: All named results of Section 4 — Proposition 1 (`proposition1_convex`, `proposition1_concave`), Lemma 1 (`lemma1_lower_bounds`, `lemma1_upper_bounds`), Corollary 1 (`corollary1_tight_bounds`), Corollary 2 (`corollary2_attacker_monotone_bound`, `corollary2_attacker_tight`), Proposition 2 (`proposition2_defender_monotone_bound`, `proposition2_defender_tight`, `dadRestrictedValue_mono`), and Corollary 3 (`corollary3_tight_lb_da`), grounded in general finite-support partition-refinement Jensen theory (`PaperLib.Optimization.StochasticProgramming.PartitionJensen`).
  - **Successive refinement framework, partition trees, and DEF (`Algorithm.lean`)**: Section 5 restricted defender master `(13)` (`defenderMasterFeasible`), cellwise and partition-level dualized attacker subproblem `(14)` (`attackerCellDual_weak_duality`, `attackerPartitionDualFeasible`), expected recourse brackets `(15)`, probability-weighted approximation error `(16)` (`dadCellError`), rectangular coordinate splitting (`refineCoord`), Section 6 multi-way partition trees (`PaperLib.Optimization.StochasticProgramming.PartitionTree`, `Optimization.PartTree`, `PartTree.node`, `PartTree.branch` for binary splits, `PartTree.toPartition`, `PartTree.condEdgeProb`, `PartTree.treeEpiEval`), attacker tree-epigraph dual `(19)` (`treeAttackerDualFeasible`), defender tree-epigraph Benders master `(20)` (`bendersLeafCut_valid`, `treeDefenderBendersFeasible`), defender and attacker deterministic equivalent formulations `(21)`–`(22)` (`defMasterFeasible`, `defProductMasterFeasible`, `defAttackerFeasible`), and Appendix A optimality certificates and finite-support convergence (`dadPartitionLowerBound_le_dadMinimaxValue`, `sra_eps_gap_certificate`, `sra_relative_eps_gap_certificate`, `sra_attacker_eps_certificate`, `sra_finite_support_exact_termination`, `card_parts_le_card_support`).
  - **Stochastic maximum-flow interdiction & series-network instantiation (`MaxFlowExample.lean`, `SeriesNetwork.lean`, `SeriesGame.lean`)**: Section 8.1 maximum-flow recourse on directed network flows (`maxFlowRecourse_eq_minCut`, `concaveOn_maxFlowRecourse`), Cormican–Morton–Wood penalized max-flow recourse (`convexOn_penalizedMaxFlowRecourse`, `penalizedMaxFlowRecourse_eq_maxFlowRecourse_of_binary`, and fractional envelope gap `penalizedMaxFlow_lt_maxFlow_fractional_witness`), dual and tree formulations `(28)`–`(29)` (`maxFlowDual_weak_duality`, `treeMaxFlowAttackerFeasible`, `MaxFlowStandardDualFeasible`, `maxFlowStandardDual_weak_duality`, `treeMaxFlowDefenderFeasible`, `treeMaxFlowDefenderFeasible.partitionBound_maxFlow_le_treeEpiEval`, `treeMaxFlowDefenderFeasible.le_partitionBound_maxFlow`), contest success probability law `(23)` (`contestStateProb`, `contestSuccessProb_binary_cases`), and concrete 3-vertex series-path (`SeriesPathHom`) instantiations (`seriesFlowRecourseLP`, `seriesNetworkGame`, `isConcaveEquivalent_seriesNetworkGame`, `seriesNetworkGame_strict_tightening`, binary `PartTree.branch` witnesses `seriesFirstArcTree` and `seriesDepthTwoTree`, `seriesDepthTwoTree_isPartitionTree_and_refines`, `seriesFirstArcTree_attackerDualFeasible`, `seriesFirstArcTree_maxFlowAttackerFeasible`, `seriesFirstArcTree_defenderFeasible`).
- **Outside formalization scope**: Empirical Gurobi branch-and-cut computational experiments on $3 \times 3$ through $9 \times 9$ grid networks reported in Section 8.2, and the specific $3 \times 3$ network capacities for the illustrative prose examples of Sections 1.1 and 7 (whose network diagrams `img/*.jpg` are absent from the source archive; the compiled TikZ refinement trees `img/tree-*.tex` and contest survival probabilities `(23)` are formalized in `SeriesGame.lean` and `MaxFlowExample.lean`).

## Section-to-Module Mapping

| Source Section (`arXiv:2409.08385v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §3, §4, §5.1, §6.1 (Definitions) | `Papers/arxiv_2409_08385/Defs.lean` | `RecourseLP`, `lpRecourse`, `lpBinaryPenaltyRecourse`, `TriLevelGame`, `IsConcaveEquivalent`, `IsProductDist`, `IsBinarySelectionFeasible`, `binaryLevelProb` |
| §3, §5.1, §6.1 (Convexity & Products) | `Papers/arxiv_2409_08385/ProblemModel.lean` | `convexOn_lpRecourse`, `concaveOn_lpPenaltyRecourse`, `concaveOn_lpBinaryPenaltyRecourse`, `lpBinaryPenaltyRecourse_eq_lpRecourse_of_binary`, `isFiniteProbDist_of_isProductDist`, `mccormick_exact_on_binary` |
| §4 (Prop. 1–2, Lem. 1, Cor. 1–3) | `Papers/arxiv_2409_08385/StructuralProperties.lean` | `proposition1_convex`, `proposition1_concave`, `lemma1_lower_bounds`, `lemma1_upper_bounds`, `corollary1_tight_bounds`, `corollary2_attacker_monotone_bound`, `proposition2_defender_monotone_bound`, `corollary3_tight_lb_da` |
| §5, §6, Appendix A (Algs. 1–4) | `Papers/arxiv_2409_08385/Algorithm.lean` | `defenderMasterFeasible`, `attackerPartitionDualFeasible`, `dadCellError`, `refineCoord`, `treeAttackerDualFeasible`, `bendersLeafCut_valid`, `treeDefenderBendersFeasible`, `defMasterFeasible`, `defAttackerFeasible`, `dadPartitionLowerBound_le_dadMinimaxValue`, `sra_eps_gap_certificate`, `sra_relative_eps_gap_certificate`, `sra_attacker_eps_certificate`, `sra_finite_support_exact_termination` |
| §7, §8.1 (Max-Flow & Contest Law) | `Papers/arxiv_2409_08385/MaxFlowExample.lean` | `maxFlowRecourse_eq_minCut`, `concaveOn_maxFlowRecourse`, `convexOn_penalizedMaxFlowRecourse`, `penalizedMaxFlowRecourse_eq_maxFlowRecourse_of_binary`, `maxFlowDual_weak_duality`, `treeMaxFlowAttackerFeasible`, `MaxFlowStandardDualFeasible`, `treeMaxFlowDefenderFeasible`, `contestStateProb`, `contestSuccessProb_binary_cases` |
| §8.1 (Series Path Recourse & Duals) | `Papers/arxiv_2409_08385/SeriesNetwork.lean` | `SeriesPathHom`, `seriesFlowRecourseLP`, `seriesFlowRecourseLP_eq_neg_maxFlow`, `seriesFlowBinaryPenalty_eq_neg_penalizedMaxFlow`, `penalizedMaxFlow_lt_maxFlow_fractional_witness` |
| §6, §7, §8.1 (Series Game & Trees) | `Papers/arxiv_2409_08385/SeriesGame.lean` | `singleArcLevelSel`, `seriesProductProb`, `seriesNetworkGame`, `isConcaveEquivalent_seriesNetworkGame`, `seriesNetworkGame_strict_tightening`, `seriesFirstArcTree`, `seriesDepthTwoTree`, `seriesDepthTwoTree_isPartitionTree_and_refines`, `seriesFirstArcTree_attackerDualFeasible`, `seriesFirstArcTree_maxFlowAttackerFeasible`, `seriesFirstArcTree_defenderFeasible` |
