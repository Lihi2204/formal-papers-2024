# Robust Model Predictive Control Exploiting Monotonicity Properties

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Moritz Heinlein, Sankaranarayanan Subramanian, and Sergio Lucia**, *"Robust Model Predictive Control Exploiting Monotonicity Properties"* (`arXiv:2408.17348v3`, DOI: `10.1109/TAC.2025.3558137`).

All declarations and proofs are verified in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record localized mathematical discrepancies identified in the source preprint *Robust Model Predictive Control Exploiting Monotonicity Properties* (`arXiv:2408.17348v3`, `main.tex`) during formalization.

### 1. Subregion Indexing Typo in Control Law Definitions (Sections III, IV-A, IV-B)

- **Location in `arXiv:2408.17348v3`**: `main.tex`, Section III (line 1020), Section IV-A (line 1145), and Section IV-B (Corollary 1, line 1239).
- **Statement in source**: Section III (line 871) defines the subregion index set as $s \in \mathcal{S} = \{1, \dots, \mu_s\}$. However, lines 1020 and 1145 write the closed-loop MPC control laws as $\pi_N^{\text{CL}}(x) = u_0^{0*}$ and $\pi_N^{\text{CL}_d}(x) = u_0^{0*}$, and line 1239 writes $u_k = \kappa(x_k, v_0^{0*})$, using a superscript $0 \notin \mathcal{S}$.
- **Resolution**: In 1-based indexing on $\mathcal{S} = \{1, \dots, \mu_s\}$, the first subregion index is $s = 1$ (formalized as `sFirst μ_s`, i.e., `0 : Fin μ_s` in 0-based `Fin` indexing). By the initial input equality constraint $u_0^1 = u_0^s$ for all $s \in \mathcal{S}$ (eqs. (5g) and (8g)), every subregion $s \in \mathcal{S}$ shares the same initial control input $u_0^{1*}$.

### 2. Omitted Coupled Terminal Constraint in Corollary 1 (Section IV-B)

- **Location in `arXiv:2408.17348v3`**: `main.tex`, Section IV-B, Corollary 1 (lines 1237–1242), together with Assumption 4 (lines 1110–1120) and Assumption 5 (lines 1233–1235).
- **Statement in source**: Corollary 1 assumes Assumptions 4 and 5 for the closed-loop system under feedback $u = \kappa(x, v)$ with coupled constraints $g(x, u) \le 0$ enforced along the prediction horizon via $d_g(x_k^{\mu_s+}, v_k^s, x_k^{1-}) \le 0$, and asserts recursive feasibility and closed-loop constraint satisfaction $g(x_k, u_k) \le 0$ for all $k \ge 0$. However, Assumption 4 only requires the terminal hyperrectangle $\mathbb{X}_f = [x_{\text{RCIS}}^{1-}, x_{\text{RCIS}}^{\mu_s+}]$ to be invariant under $d_{f_\kappa}$ for some terminal parameters $v_{\text{RCIS}}^s$, without requiring $d_g(x_{\text{RCIS}}^{\mu_s+}, v_{\text{RCIS}}^s, x_{\text{RCIS}}^{1-}) \le 0$ (or even $g(x, \kappa(x, v_{\text{RCIS}}^s)) \le 0$ on $\mathbb{X}_f$).
- **Why the literal statement fails**: In the standard recursive-feasibility shifting argument at step $k + 1$, the shifted candidate trajectory appends the terminal subregion boxes $[x_{\text{RCIS}}^{s-}, x_{\text{RCIS}}^{s+}]$ and terminal parameters $v_{N-1}^{s,\text{cand}} = v_{\text{RCIS}}^s$ at the end of the horizon, which requires $d_g(x_{\text{RCIS}}^{\mu_s+}, v_{\text{RCIS}}^s, x_{\text{RCIS}}^{1-}) \le 0$ for every $s \in \mathcal{S}$. Without this condition, a feasible trajectory at $k = 0$ can drive the state into $\mathbb{X}_f$ at $k = 1$ where no $v$ satisfies $d_g(x_1, v, x_1) \le 0$.
- **Counterexample (`exists_uncoupledTerminal_coupledFeedbackMPC_infeasible_witness` in `Papers/arxiv_2408_17348/CoupledFeedbackAndCaseStudy.lean`)**:
  Consider the 1D linear system $f(x, u, p) = 2x + u + p$ under stabilizing feedback $\kappa(x, v) = -2x + v$ (so $f_\kappa(x, v, p) = v + p$), with $\mathbb{X} = \mathbb{X}_f = [-2, 2]$, $\mathbb{U} = [-1, 1]$, $\mathbb{P} = [-1/2, 1/2]$, $\mu_s = 1$, $N = 2$, coupled constraints $g(x, u) = (x - 2, -2 - x, u - 1, -1 - u)^\top \le 0$, and decomposition functions $d_{f_\kappa}(x_1, p_1, v, x_2, p_2) = v + p_1$ and $d_g(x^+, v, x^-) = (x^+ - 2, -2 - x^-, -2x^- + v - 1, 2x^+ - v - 1)^\top$.
  - With $v_{\text{RCIS}}^1 = 0$, every uncoupled terminal condition holds ($[-2, 2] \subseteq \mathbb{X}$, $v_{\text{RCIS}}^1 \in \mathbb{U}$, and $d_{f_\kappa}(\pm 2, \pm 1/2, 0, \mp 2, \mp 1/2) = \pm 1/2 \in [-2, 2]$), while $d_g(2, 0, -2)_3 = 3 > 0$.
  - From $x_0 = 1/2$ with quadratic objective $J = (v_0^1 - 1/2)^2$, the unique optimal solution at $k = 0$ has $v_0^{1*} = 1/2$ (with $x_1^- = 0$, $x_1^+ = 1$, $v_1^1 = 1$, $x_2^- = 1/2$, $x_2^+ = 3/2$).
  - Under disturbance $p_0 = 1/2 \in \mathbb{P}$, the closed-loop state becomes $x_1 = 2(1/2) + (-2(1/2) + 1/2) + 1/2 = 1 \in \mathbb{X}_f$, at which any feasible prediction must satisfy $v_0^1 \ge 2x_1 - 1 = 1$, hence $x_1^+ \ge v_0^1 + 1/2 \ge 3/2$, hence $v_1^1 \ge 2x_1^+ - 1 \ge 2$, and therefore $x_2^+ \ge v_1^1 + 1/2 \ge 5/2 > 2$, violating $[x_2^-, x_2^+] \subseteq \mathbb{X}_f$.
- **Adjusted formulation (`IsCoupledFeedbackTerminalSet` and `coupledFeedbackMPC_closedLoop_invariant` in `Papers/arxiv_2408_17348/Defs.lean` and `Papers/arxiv_2408_17348/CoupledFeedbackAndCaseStudy.lean`)**:
  Adding the terminal coupled-constraint inequality
  $$d_g(x_{\text{RCIS}}^{\mu_s+}, v_{\text{RCIS}}^s, x_{\text{RCIS}}^{1-}) \le 0 \quad \forall s \in \mathcal{S}$$
  to the terminal set hypothesis (`IsCoupledFeedbackTerminalSet`) restores one-step recursive feasibility and closed-loop coupled constraint satisfaction $g(x_k, u_k) \le 0$ for all $k \ge 0$.

## Source & Attribution

- **Title**: *Robust Model Predictive Control Exploiting Monotonicity Properties*
- **Author(s)**: Moritz Heinlein, Sankaranarayanan Subramanian, Sergio Lucia
- **Copyright**: Copyright © 2025 Moritz Heinlein, Sankaranarayanan Subramanian, Sergio Lucia (author preprint licensed under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2408.17348 (`arXiv:2408.17348v3`); DOI: https://doi.org/10.1109/TAC.2025.3558137; arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- **`Papers/arxiv_2408_17348.lean`**: Umbrella module re-exporting the entire formalization under `Papers.arxiv_2408_17348`.
- **`Papers/arxiv_2408_17348/BoxPartition.lean`** (Section III, Figures 1–2):
  - `IsBoxPartitionConstraint`: admissibility of hyperrectangle partitioning inequalities $h(x_k^{[1:\mu_s]\pm}) \le 0$.
  - `BoxSplitTree`, `BoxSplitTree.evalBoxes`, `BoxSplitTree.constraintFun`, `isBoxPartitionConstraint_boxSplitTree`: recursive binary search-tree (k-d tree) partitions (Figure 2b).
  - `fig1PartitionTree`, `SatisfiesFig1Constraints`, `fig1PartitionTree_iff_satisfiesFig1Constraints`: exact equivalence with the explicit 2D four-subregion constraints in Figure 1.
  - `slabSplitTree`, `cartesianGridTree`, `cartesianGridTree_leafCount`: grid-like partitions (Figure 2a) as special cases of binary split trees.
- **`Papers/arxiv_2408_17348/Defs.lean`** (Sections II–IV):
  - `prop_reach_sets`, `prop_reach_sets_tightest` (Proposition 1): one-step hyperrectangular reachable-set enclosure and tightness for monotone systems.
  - `rem_box_constraints_convex`, `rem_box_constraints_polytope` (Remark 3): vertex enumeration for convex state sets and positive/negative matrix splitting for polytopic state sets.
  - `prop_reach_sets_mixed_mon` (Proposition 2), `prop_tight_decomp` (Proposition 3), `rem_linear_decomp` (Remark 4), `termwise_sum_relaxation`: mixed-monotone reachable sets, tight minimax decomposition functions, linear matrix splitting, and termwise sum relaxations.
  - `IsMixedMonotoneMPCFeasible`, `IsMonotoneMPCFeasible`, `monotoneMPCFeasible_openLoop_iff`, `IsMixedMonotoneTerminalSet`, `IsMixedMonotoneTerminalSet.isRobustControlInvariantSet`, `closedLoopState`, `IsMixedMonotoneMPCOptimal`, `closedLoopOptimalMPCLaw`, `IsRelaxedTerminalMixedMonotoneMPCFeasible`, `IsCoupledConstraintDecomp`, `IsCoupledFeedbackMPCFeasible`, `IsCoupledFeedbackTerminalSet`: core MPC feasibility, terminal invariance, and closed-loop rollout predicates.
- **`Papers/arxiv_2408_17348/RecursiveFeasibility.lean`** (Sections III & IV-A, Theorems 1 & 2):
  - `shiftBoxes`, `shiftCtrls`, `step_feasible_on_one`, `step_feasible_on_add_two`, `mixedMonotoneMPC_step_feasible`: horizon-shifting construction and one-step recursive feasibility.
  - `mixedMonotoneMPC_closedLoop_invariant` (**Theorem 2**): closed-loop state/input constraint satisfaction and recursive feasibility of $\mathcal{P}_N^{\text{CL}_d}(x_k)$.
  - `monotoneMPC_closedLoop_invariant` (**Theorem 1**) and `openLoopMonotoneMPC_closedLoop_invariant`: closed-loop invariance and recursive feasibility of $\mathcal{P}_N^{\text{CL}}(x_k)$ and its open-loop ($\mu_s = 1$) specialization $\mathcal{P}_N^{\text{OL}}(x_k)$.
  - `exists_fin2_partitionedMPC_feasible_witness`: non-vacuity witness for a multi-region ($\mu_s = 2$) partitioned terminal set and MPC trajectory on an open-loop unstable scalar system.
- **`Papers/arxiv_2408_17348/OptimalityAndRelaxedTerminal.lean`** (Sections III & IV-A):
  - `exists_optimal_mixedMonotoneMPCSol_of_isCompact`, `exists_optimal_mixedMonotoneMPCSol_of_isCompact_fin1`, `exists_optimal_mixedMonotoneMPCSol_of_isCompact_terminalPart`: Weierstrass global minimizer attainment for compact input sets $\mathbb{U}$ and continuous $h, J$.
  - `closedLoopOptimalMPCLaw_invariant`, `exists_closedLoopOptimalMPCLaw_invariant_of_isCompact`: closed-loop invariance and recursive feasibility for global-minimizer MPC feedback laws.
  - `relaxedTerminalMixedMonotoneMPC_step_feasible`, `relaxedTerminalMixedMonotoneMPC_closedLoop_invariant`, `exists_fin1_relaxedTerminalMPC_feasible_witness`: closed-loop recursive feasibility when replacing the explicit terminal set by the implicit terminal inclusion $[x_N^{s-}, x_N^{s+}] \subseteq [x_{N-1}^{1-}, x_{N-1}^{\mu_s+}]$.
- **`Papers/arxiv_2408_17348/CoupledFeedbackAndCaseStudy.lean`** (Sections IV-B & V, Corollary 1):
  - `exists_isCoupledConstraintDecomp`, `affineCoupledConstraintDecomp`, `isCoupledConstraintDecomp_affine`: existence of coupled state-input decomposition functions (Assumption 5) and explicit construction for polytopic constraints under affine feedback.
  - `coupledFeedbackMPC_step_feasible`, `coupledFeedbackMPC_closedLoop_invariant` (**Corollary 1**): closed-loop coupled constraint satisfaction $g(x_k, u_k) \le 0$ and recursive feasibility under feedback policies $u = \kappa(x, v)$ with the repaired coupled terminal condition.
  - `exists_uncoupledTerminal_coupledFeedbackMPC_infeasible_witness`: 1D linear counterexample demonstrating infeasibility at step $k = 1$ when the terminal coupled-constraint bound is omitted.
  - `CSTRParams`, `cstrRate1`, `cstrRate2`, `cstrCascadeRHS`, `cstrStageCost`, `cstrTerminalCost`, `cstrStateInBox`, `cstrFeedConstraints`, `cstrCascadeRHS_continuousOn`, `cstrCascadeRHS_not_monotone`: continuous-time $n_R$-reactor CSTR cascade dynamics, quadratic tracking stage cost, box and feed constraints, continuity on the physical temperature domain, and proof that the CSTR cascade is neither state-monotone nor parameter-monotone.

## Scope & Foundations

Every mathematical definition, assumption, proposition, theorem, corollary, remark, and analytical model in `arXiv:2408.17348v3` (Sections II–V) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Floating-point simulation trajectories and solver runtimes reported in Section V (Figure 4 and Table I) are empirical numerical illustrations of the formalized controllers and are outside the theorem scope.

Reusable paper-independent foundations for monotone and mixed-monotone discrete-time systems, linear matrix splitting, termwise decomposition calculus, vertex/polyhedral box containment, and tight minimax decomposition functions are provided in `PaperLib/Optimization/Control/MixedMonotone.lean` and `PaperLib/Optimization/Control/TightDecomposition.lean`.
