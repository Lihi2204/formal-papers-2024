# Scenario Reduction with Guarantees for Stochastic Optimal Control of Linear Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Scenario Reduction with Guarantees for Stochastic Optimal Control of Linear Systems* by Francesco Cordiano and Bart De Schutter (`arXiv:2404.07746v1`).

## Formalization Notes

The notes below record two minor statement discrepancies identified while formalizing *Scenario Reduction with Guarantees for Stochastic Optimal Control of Linear Systems* by Francesco Cordiano and Bart De Schutter (`arXiv:2404.07746v1`, `root.tex`). Both items are benign presentation typos in the preprint and are resolved cleanly in the Lean 4 formalization.

### 1. Uniform-Weight $k$-Means Center Formula in Lemma 1(a) (`root.tex`, line 292)

- **Source statement**: Under the equal-probability assumption $p^{(h)} = 1/M$ for $h = 1, \dots, M$, item (a) of Lemma 1 writes the $\ell_2$ cluster center update as
  $$\tilde{\eta}^{(j)} = \frac{\sum_{h \in \mathcal{C}^{(j)}} p^{(h)} \eta^{(h)}}{|\mathcal{C}^{(j)}|}.$$
- **Note**: Because $p^{(h)} = 1/M$ is already included inside the numerator, dividing by $|\mathcal{C}^{(j)}|$ yields $\frac{1}{M |\mathcal{C}^{(j)}|} \sum_{h \in \mathcal{C}^{(j)}} \eta^{(h)}$, which differs from the cluster sample mean by a factor of $1/M$. In Remark 2 (`root.tex`, line 300), the authors give the exact weighted-average formula
  $$\tilde{\eta}^{(j)} = \frac{\sum_{h \in \mathcal{C}^{(j)}} p^{(h)} \eta^{(h)}}{\sum_{h \in \mathcal{C}^{(j)}} p^{(h)}},$$
  which reduces to $\frac{1}{|\mathcal{C}^{(j)}|} \sum_{h \in \mathcal{C}^{(j)}} \eta^{(h)}$ when $p^{(h)} = 1/M$.
- **Formalization & Counterexample**:
  - `weightedClusterMean` in [`Papers/arxiv_2404_07746/ScenarioReduction.lean`](Papers/arxiv_2404_07746/ScenarioReduction.lean) implements the normalized weighted average $\frac{\sum_{h \in C} p^{(h)} \eta^{(h)}}{\sum_{h \in C} p^{(h)}}$, and `weightedClusterMean_uniform` proves its equality with $\frac{1}{|C|} \sum_{h \in C} \eta^{(h)}$ under uniform weights.
  - `lemma1a_literal_formula_suboptimal` in [`Papers/arxiv_2404_07746/OutOfSampleGuarantees.lean`](Papers/arxiv_2404_07746/OutOfSampleGuarantees.lean) exhibits $M = 2$, $p^{(0)} = p^{(1)} = 1/2$, $C = \{0, 1\}$, and $\eta^{(0)} = \eta^{(1)} = 2$, where the literal expression $\sum_{h \in C} p^{(h)} \eta^{(h)} / |C| = 1$ attains strictly higher weighted $\ell_2$ objective ($1$) than the true minimizer $2$ ($0$).

### 2. Clustering-Loss Upper Bound for $l = 2$ in Remark 3 (`root.tex`, lines 394–398)

- **Source statement**: In Remark 3, the performance-bound inequality in Eq. (36) writes
  $$J^\star(x_t, \mathbb{P}) - \tilde{J}^\star(x_t, \tilde{\mathbb{P}}) \le \|\mathbf{\Gamma}\|_1 \sum_{j=1}^{\tilde{M}} \sum_{h \in \mathcal{C}^{(j)}} p^{(h)} \|\boldsymbol{\eta}^{(h)}_t - \tilde{\boldsymbol{\eta}}^{(j)}_t\|_1 \le \|\mathbf{\Gamma}\|_1 \mathscr{L}(\tilde{\mathcal{S}}),$$
  where $\mathscr{L}(\tilde{\mathcal{S}}) = \sum_{j=1}^{\tilde{M}} \sum_{h \in \mathcal{C}^{(j)}} p^{(h)} \|\boldsymbol{\eta}^{(h)}_t - \tilde{\boldsymbol{\eta}}^{(j)}_t\|_l^l$ with $l \in \{1, 2\}$.
- **Note**: For $l = 1$ (the $k$-medians case), $\|\delta\|_1^1 = \|\delta\|_1$, so the second inequality holds with equality. For $l = 2$ (the squared $\ell_2$ loss), $\|\delta\|_1 \le \|\delta\|_2^2$ can fail when $0 < \|\delta\|_2 < 1$; instead, Cauchy–Schwarz and Jensen's inequality yield the sharp bound
  $$\sum_{j=1}^{\tilde{M}} \sum_{h \in \mathcal{C}^{(j)}} p^{(h)} \|\boldsymbol{\eta}^{(h)}_t - \tilde{\boldsymbol{\eta}}^{(j)}_t\|_1 \le \sqrt{n N \cdot \mathscr{L}_{l=2}(\tilde{\mathcal{S}})}.$$
- **Formalization & Counterexample**:
  - `optimalCost_sub_reduced_le_l1_loss` in [`Papers/arxiv_2404_07746/OutOfSampleGuarantees.lean`](Papers/arxiv_2404_07746/OutOfSampleGuarantees.lean) proves the exact linear bound $\|\mathbf{\Gamma}\|_1 \mathscr{L}_{l=1}(\tilde{\mathcal{S}})$ for $l = 1$, and `optimalCost_sub_reduced_sq_le_l2_loss` proves the one-sided Cauchy–Schwarz/Jensen bound $(\max(0, J^\star - \tilde{J}^\star))^2 \le \|\mathbf{\Gamma}\|_1^2 (n N) \mathscr{L}_{l=2}(\tilde{\mathcal{S}})$ for $l = 2$.
  - `remark3_l2_small_residual_counterexample` in [`Papers/arxiv_2404_07746/OutOfSampleGuarantees.lean`](Papers/arxiv_2404_07746/OutOfSampleGuarantees.lean) verifies the scalar residual $\delta = 1/2$ with $p^{(0)} = 1$, where $\|\delta\|_1 = 1/2 > 1/4 = \|\delta\|_2^2$.

## Source & Attribution

- **Title**: *Scenario Reduction with Guarantees for Stochastic Optimal Control of Linear Systems*
- **Author(s)**: Francesco Cordiano, Bart De Schutter
- **Copyright**: Copyright © 2024 Francesco Cordiano, Bart De Schutter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07746v1 (`arXiv:2404.07746v1`, submitted 2024-04-11); arXiv `math.OC`, `cs.SY`, `eess.SY` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, algorithms, and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero custom axioms.

The formalization covers all analytical definitions and theoretical results in Sections II–IV of `arXiv:2404.07746v1` together with the linear system dynamics of the numerical example in Section V (empirical MILP solver timing and simulation plots in Section V are outside scope).

## Module Overview

- [`Papers/arxiv_2404_07746/ProblemSetup.lean`](Papers/arxiv_2404_07746/ProblemSetup.lean): Section II notation and problem setup — Pontryagin difference $A \ominus B$ (`pontryaginDiff`) and inclusion $(A \ominus B) \oplus B \subseteq A$ (`pontryaginDiff_add_subset`), vector and induced matrix $\ell_1$ norms (`l1Norm`, `matrixL1Norm`, `l1Norm_mulVec_le`), lifted horizon prediction matrices $\mathbf{F}, \mathbf{G}, \mathbf{\Gamma}$ (`liftedStateMat`, `liftedInputMat`, `liftedDisturbanceMat`), equivalence with discrete-time linear trajectories (`liftedTrajectory_eq_disturbanceTrajectory`), polytopic horizon constraints (`polytopeSet`, `stackHorizon_mem_liftedPolytope_iff`), scenario objective (`liftedCost`), chance-constrained feasible set (`feasibleInputSet`, bridged to `ChanceConstrained.IsWeightedJCCFeasible`), and optimal value (`optimalCost`).
- [`Papers/arxiv_2404_07746/ScenarioReduction.lean`](Papers/arxiv_2404_07746/ScenarioReduction.lean): Section III scenario reduction — powered $\ell_l$ clustering objective (`clusteringLoss`, `partitionClusteringLoss`), reduced scenario probabilities (`reducedWeights`, `isProbWeights_reducedWeights`), weighted $\ell_2$ cluster mean optimality (`weightedClusterMean_minimizes_l2`) and uniform-weight specialization (`weightedClusterMean_uniform`), coordinate-wise weighted $\ell_1$ median existence and optimality (`exists_isWeightedMedian1D`, `weightedClusterMedian_minimizes_l1`), Lloyd-style iterative clustering (`scenarioReductionStep`), monotone descent (`clusteringLoss_scenarioReductionStep_le`), unconditional finite convergence within $(2^M)^{\tilde{M}}$ iterations (`exists_stationary_iterate`), and finite convergence within $\tilde{M}^M$ iterations under the hypothesis that every Voronoi cluster remains nonempty for all $t \le \tilde{M}^M$ (`exists_stationary_iterate_le_card`).
- [`Papers/arxiv_2404_07746/OutOfSampleGuarantees.lean`](Papers/arxiv_2404_07746/OutOfSampleGuarantees.lean): Section IV out-of-sample guarantees and Section V linear system instantiation — tightened feasible set $\tilde{\mathcal{F}}(x_t, \tilde{\mathbb{P}})$ (`tightenedFeasibleInputSet`), out-of-sample chance-constraint feasibility (`tightenedFeasibleInputSet_subset_feasibleInputSet`), cost perturbation bound (`abs_liftedCost_sub_le`), out-of-sample cost upper bound (`reduced_optimalCost_add_correction_ge`), performance gap bounds in terms of $\ell_1$ and squared $\ell_2$ clustering losses (`optimalCost_sub_reduced_le_l1_loss`, `optimalCost_sub_reduced_sq_le_l2_loss`), joint over-approximation guarantee (`joint_out_of_sample_guarantee`), and concrete instantiation on the Section V two-dimensional system (`exampleSystemA`, `exampleSystemB`, `exists_nondegenerate_oos_instance`).

## Statement Notes

Minor typographical discrepancies between literal formulas in `arXiv:2404.07746v1` and the exact mathematical statements proved in Lean are documented with verified counterexample witnesses in `## Formalization Notes`.
