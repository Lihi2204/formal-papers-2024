# Mixed-Integer Linear Optimization for Cardinality-Constrained Random Forests

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jan Pablo Burgard, Maria Eduarda Pinheiro, and Martin Schmidt, *Mixed-Integer Linear Optimization for Cardinality-Constrained Random Forests* (`arXiv:2405.09832`, 2024-05-16), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Jan Pablo Burgard, Maria Eduarda Pinheiro, and Martin Schmidt, *Mixed-Integer Linear Optimization for Cardinality-Constrained Random Forests*, `arXiv:2405.09832` (2024-05-16).

### 1. Residual Cardinality Target $\bar{\lambda}$ in Algorithm 1 (`algorithm.tex`, Step 18)

- **Compiled location**: Section 4, Algorithm 1 (`p-C^2RF: Preprocessing and Solving C^2RF`, Step `\label{algo:step18}` in `algorithm.tex`, line 31).
- **Note**: Step 18 of Algorithm 1 prints
  $$\bar{\lambda} = \min\{0, \lambda - \beta\},$$
  whereas the derivation in Section 3 (`preprocessing.tex`, lines 271–281) specifies that if $|\mathcal{P}| = \beta \ge \lambda$ then $\bar{\lambda}$ is set to $0$, and if $|\mathcal{P}| = \beta < \lambda$ then $\bar{\lambda}$ is set to $\lambda - \beta$, i.e.,
  $$\bar{\lambda} = \max\{0, \lambda - \beta\}.$$
  When $\beta < \lambda$, $\min\{0, \lambda - \beta\} = 0 \neq \lambda - \beta$, which sets the reduced target positive count to $0$ instead of $\lambda - \beta$ and causes the reduced MILP to select suboptimal solutions for `(P1)`. When $\beta > \lambda$, $\min\{0, \lambda - \beta\} = \lambda - \beta < 0$ rather than $0$.
- **Counterexample (`Papers.arxiv_2405_09832.exists_counterexample_printed_algorithm1`)**: In [`Papers/arxiv_2405_09832/Algorithm.lean`](Papers/arxiv_2405_09832/Algorithm.lean), consider $t = 1$, $m = 1$, $R = [-1] \in \{-1, 1\}^{1 \times 1}$, $\lambda = 1$, $\ell = 1/2$, $u = 2$, and $M = u t + 1 = 3$. No variables are fixed ($\beta = 0$, $\gamma = 0$). With $\bar{\lambda}_{\mathrm{printed}} = \min\{0, 1 - 0\} = 0$ and $\bar{\eta}_{\mathrm{printed}} = \max\{0, 1 - 0 - 0 - 0\} = 1$, the point $(\alpha^* = (1), \eta^* = 0, z^* = (0))$ is feasible and optimal for the printed Algorithm 1 MILP with objective $0$, whereas in `(P1)` every feasible solution has $z_1 = 0$ and $\eta \ge |0 - 1| = 1$ (so $(\alpha^*, 0, z^*)$ is infeasible for `(P1)` and no lifted feasible point achieves $\eta < 1$).
- **Adjusted formulation (`Papers.arxiv_2405_09832.isOptimalC2RF_iff_exists_isOptimalReducedC2RF_of_le`, `isOptimalC2RF_iff_exists_isOptimalReducedC2RF_of_gt`)**: Replacing $\min\{0, \lambda - \beta\}$ with $\bar{\lambda} = \max\{0, \lambda - \beta\}$ (`repairedLambdaBar`) and $\bar{\eta} = \max\{\bar{\lambda}, m - \beta - \gamma - \bar{\lambda}\}$ (`repairedEtaBar`) restores exact equivalence between Algorithm 1 and `(P1)`: for $\beta \le \lambda$, feasible and optimal solution sets correspond bijectively with identical objective $\eta$; for $\beta > \lambda$, optimal lifted solutions coincide with objective shift $\eta_{\mathrm{P1}} = (\beta - \lambda) + \eta_{\mathrm{red}}$.

## Source & Attribution

- **Title**: *Mixed-Integer Linear Optimization for Cardinality-Constrained Random Forests*
- **Author(s)**: Jan Pablo Burgard, Maria Eduarda Pinheiro, Martin Schmidt
- **Copyright**: Copyright © 2024 Jan Pablo Burgard, Maria Eduarda Pinheiro, Martin Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09832 (`arXiv:2405.09832v2`, submitted 2024-05-16); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All paper-specific definitions, theorems, and witnesses live inside `namespace Papers.arxiv_2405_09832` and are exported through [`Papers/arxiv_2405_09832.lean`](Papers/arxiv_2405_09832/):

- **[`Formulation.lean`](Papers/arxiv_2405_09832/Formulation.lean)** (`MILP-formulation.tex`, Section 2):
  - Models tree classification matrices $R \in \{-1, 1\}^{t \times m}$ (`IsSignMatrix`), column slices (`treeCol`), majority-vote scores (`majorityVoteScore`), and equal-weight reduction (`dotProduct_const_treeCol`, `zero_lt_dotProduct_const_iff`, `dotProduct_const_lt_zero_iff`).
  - Formalizes the cardinality-constrained random forest MILP (`P1`) via `IsFeasibleC2RF`, `IsOptimalC2RF`, and the `MixedBinaryProgram` representation `c2rfProgram`.
  - Proves **Proposition 1 (`BIGM`)**: `M = u * t + 1` (`validBigM`) and every `M ≥ validBigM t u` preserves exact feasibility and optimality relative to the disjunctive indicator model (`isFeasibleC2RF_of_ge_validBigM_iff_indicator`, `isOptimalC2RF_of_ge_validBigM_iff_indicator`), and proves sharpness whenever `1 ≤ u * t` and `M < validBigM t u` (`exists_cut_off_of_lt_validBigM`, `exists_optimal_cut_off_of_lt_validBigM`).
  - Proves **Proposition 2 (`propeta`)**: when `0 ≤ η ≤ \bar{η}` is relaxed to `0 ≤ η` (`IsFeasibleC2RFUnboundedEta`), every optimal solution satisfies `η ≤ \bar{η} = \max\{\lambda, m - \lambda\}` (`eta_le_etaUpperBound_of_isOptimalC2RFUnboundedEta`) and the optimal solution sets coincide (`isOptimalC2RFUnboundedEta_iff_isOptimalC2RF`).
  - Includes a concrete $3 \times 3$ non-vacuity and separation witness (`exists_c2rf_nonvacuity_witness`).

- **[`Preprocessing.lean`](Papers/arxiv_2405_09832/Preprocessing.lean)** (`preprocessing.tex`, Section 3):
  - Proves **Proposition 3 (`prop:equalclass`)**: exact feasibility and optimality equivalence between `(P1)` and the point-reduced MILP `(P2)` obtained by collapsing identical unlabeled-point classification columns $\mathcal{K} = \{i \in [1, m] : r_i = r_k\}$ (`exists_isFeasibleC2RF_iff_exists_isFeasibleC2RFEqualClass`, `exists_isOptimalC2RF_iff_exists_isOptimalC2RFEqualClass`).
  - Proves **Proposition 4 (`prop:equaltrees`)**: exact feasibility and optimality equivalence between `(P1)` and the tree-reduced MILP `(P3)` obtained by averaging weights over identical decision-tree rows $\mathcal{G} = \{j \in [1, t] : r^g = r^j\}$ (`exists_isFeasibleC2RF_iff_exists_isFeasibleC2RFEqualTrees`, `exists_isOptimalC2RF_iff_exists_isOptimalC2RFEqualTrees`).
  - Proves **Proposition 5 (`propfix`)**: deterministic variable fixing $z_i = 1$ when $\varphi_i = -u|\mathcal{A}_i| + \ell|\mathcal{B}_i| \ge 1$ (`IsFeasibleC2RF.eq_one_of_one_le_varFixLowerScore`) and $z_i = 0$ when $\phi_i = -\ell|\mathcal{A}_i| + u|\mathcal{B}_i| \le -1$ (`IsFeasibleC2RF.eq_zero_of_varFixUpperScore_le_neg_one`), disjointness of $\mathcal{P}$ and $\mathcal{N}$, and the residual cardinality-target decomposition on free variables (`IsFeasibleC2RF.sum_z_eq_card_fixedPosSet_add_free`).
  - Includes a $3 \times 4$ non-vacuity witness exercising all three reductions simultaneously (`exists_preprocessing_witness`).

- **[`Algorithm.lean`](Papers/arxiv_2405_09832/Algorithm.lean)** (`branching-prio.tex` & `algorithm.tex`, Section 4):
  - Formalizes vote-margin branching scores $\theta_i = |\mathrm{mean}(r_i)|$ (`branchingScore`) and ascending-order priority ranks $\xi_i$ (`branchingPriority`), proving strict monotonicity (`branchingPriority_strictMono_of_lt`).
  - Formalizes two-stage quotient compression (`Rbar` with column weights $w_k$, `S` with row weights $v_g$, fixed sets `KPos` and `KNeg`, $\beta = \sum_{k \in K_{\mathrm{pos}}} w_k$, $\gamma = \sum_{k \in K_{\mathrm{neg}}} w_k$) and the reduced MILP in `p-C^2RF` (Algorithm 1, `algopre`).
  - Proves exact feasibility and optimality equivalence between `(P1)` and Algorithm 1 under the repaired residual cardinality target $\bar{\lambda} = \max\{0, \lambda - \beta\}$ (`isOptimalC2RF_iff_exists_isOptimalReducedC2RF_of_le` for $\beta \le \lambda$, and `isOptimalC2RF_iff_exists_isOptimalReducedC2RF_of_gt` for $\beta > \lambda$).
  - Formalizes a standing-assumption counterexample (`exists_counterexample_printed_algorithm1`) for the printed expression $\bar{\lambda} = \min\{0, \lambda - \beta\}$ in `algorithm.tex` Step 18, and constructs a non-degenerate $4 \times 5$ intended-domain witness (`exists_pc2rf_nontrivial_witness`).

- **[`Evaluation.lean`](Papers/arxiv_2405_09832/Evaluation.lean)** (`numerical-results.tex` & `simple-sample-numerical-results.tex`, Section 5 & Appendix A):
  - Formalizes feature midrange centering (`featureMidrange`, `centerFeature`) and affine range rescaling (`rescaleFeature`, `rescaleFeatureUpperShift`).
  - Formalizes runtime empirical cumulative distribution function (ECDF) performance profiles $\gamma_s(\sigma)$ (`runtimeProfile`), proving exact equality with `ProbabilityTheory.empiricalCdfOfFintype` (`runtimeProfile_eq_empiricalCdfOfFintype`), `[0, 1]` bounds, monotonicity, and solver-dominance order reversal (`runtimeProfile_le_of_pointwise_le`).
  - Formalizes binary confusion-matrix accuracy (`AC`), Matthews correlation coefficient (`MCC`), and the improvement differences $\overline{\AC} = \AC_{\mathrm{p\text{-}C^2RF}} - \AC_{\mathrm{RF}}$ (`deltaAccuracy`) and $\overline{\MCC} = \MCC_{\mathrm{p\text{-}C^2RF}} - \MCC_{\mathrm{RF}}$ (`deltaMCC`) atop [`PaperLib/Statistics/Classification/ConfusionMatrix.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Classification/ConfusionMatrix.lean), together with a concrete biased-sample separation witness (`exists_biased_sample_strict_improvement`).

## Scope & Formalization Notes

- **Mathematical scope**: Every mathematical definition, optimization formulation, preprocessing reduction, algorithm equivalence, and evaluation metric in `arXiv:2405.09832` (2024-05-16) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical runtime tables and benchmark plots from PMLB datasets (Section 5.1–5.5 and Appendix A tables) are computational experiments outside the deductive theorem statements, while all underlying mathematical definitions and metrics (`\gamma_s`, `AC`, `MCC`, `\overline{AC}`, `\overline{MCC}`, and feature scaling) are formalized in `Evaluation.lean`.
- **Statement discrepancies**: One typographical sign/extremum discrepancy in Step 18 of Algorithm 1 (`algorithm.tex`, line 31: $\bar{\lambda} = \min\{0, \lambda - \beta\}$ instead of $\bar{\lambda} = \max\{0, \lambda - \beta\}$) is documented with a concrete counterexample and exact amended theorem in `## Formalization Notes` and [`Algorithm.lean`](Papers/arxiv_2405_09832/Algorithm.lean).
