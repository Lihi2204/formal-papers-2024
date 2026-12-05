# Recursively Feasible Stochastic Model Predictive Control for Time-Varying Linear Systems Subject to Unbounded Disturbances

Lean 4 formalization of Jacob W. Knaup and Panagiotis Tsiotras, *Recursively Feasible Stochastic Model Predictive Control for Time-Varying Linear Systems Subject to Unbounded Disturbances* (`arXiv:2410.11107`).

## Formalization Notes

The notes below record two formalization notes comparing the compiled source (`main.tex`, `arXiv:2410.11107`) with the Lean 4 formalization in `Papers/arxiv_2410_11107/`.

### 1. Quantifier Order Between Theorem 1 (`thm:sufficient_conditions_recursive_feasibility`) and Theorem 2 (`thm:terminal_constraints`)

- **Compiled location**: `main.tex`, lines 371–382 (`eq:terminal_invariance`) and lines 530–554 (`thm:terminal_constraints`, `eq:terminal_set_comp`).
- **Note**: In `thm:sufficient_conditions_recursive_feasibility`, the terminal invariance condition `eq:terminal_invariance` quantifies the policy before the system parameters: given $\mu \in \mathcal{X}_f^\mu$ and $\Sigma \preceq \Sigma_f$, there exists a single policy $\rho(\cdot)$ working simultaneously for all $(A, B, D, r) \in \mathcal{S}$. In contrast, `thm:terminal_constraints` (`eq:terminal_set_comp`) defines $\mathcal{X}_f^\mu$ via vertex-wise control invariance: for each vertex $\ell \in \{1, \dots, N_p\}$, there exists $v_\ell \in \mathcal{U}_{\mathrm{safe}}$ (depending on $\ell$) such that $A^\ell \mu + B^\ell v_\ell + r^\ell \in \mathcal{X}_f^\mu$. When $v_\ell$ depends on $\ell$, a single parameter-independent policy $\rho$ need not exist, and when $B^\ell$ also varies with $\ell$, convex combinations $A \mu + B v + r$ need not remain invariant under $\mathcal{U}_{\mathrm{safe}}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2410_11107.terminal_constraints_quantifier_counterexample` (`RecursiveFeasibility.lean`) constructs a one-dimensional two-vertex system ($A^1 = A^2 = 0$, $B^1 = B^2 = 1$, $r^1 = 2$, $r^2 = -2$, $\mathcal{X}_{\mathrm{safe}} = [-1, 1]$, $\mathcal{U}_{\mathrm{safe}} = [-3, 3]$) where $0 \in \mathcal{X}_f^\mu$ under `eq:terminal_set_comp`, yet no single $\ell$-independent policy satisfies `UniformTerminalInvariance`.
  - `Papers.arxiv_2410_11107.terminal_constraints_uniform_invariance` proves the full parameter-uniform terminal invariance condition (`UniformTerminalInvariance`) when $\mathcal{X}_f^\mu$ is defined with a vertex-uniform safe input (`uniformMaxRobustControlInvariantSet`).
  - `Papers.arxiv_2410_11107.terminal_constraints_constant_B_invariance` proves parameter-adapted terminal invariance (`TerminalInvariance`, which suffices for recursive feasibility in `sufficient_conditions_recursive_feasibility_of_terminalInvariance`) under the paper's exact vertex-wise set `maxRobustControlInvariantSet` whenever the input matrix $B^\ell$ is shared across vertices (as in the Section 4 vehicle model).

### 2. Summation Index in Auxiliary Error Parameterization (`eq:aux_var_parameterization`)

- **Compiled location**: `main.tex`, line 738 (`eq:aux_var_parameterization`).
- **Note**: Line 738 writes $u_{t|k} = v_{t|k} + \sum_{i=k}^{t} K_{t, i|k} y_{t|k}$ with $y_{t|k}$ instead of $y_{i|k}$ inside the sum over $i = k, \dots, t$. The matrix form in `eq:change_of_variables` (lines 804–814) confirms that the summand is $K_{t, i|k} y_{i|k}$, which is used in `DisturbanceFeedbackPolicy.eval` (`ConvexFormulation.lean`).

## Source & Attribution

- **Title**: *Recursively Feasible Stochastic Model Predictive Control for Time-Varying Linear Systems Subject to Unbounded Disturbances*
- **Author(s)**: Jacob W. Knaup, Panagiotis Tsiotras
- **Copyright**: Copyright © 2024 Jacob W. Knaup, Panagiotis Tsiotras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11107 (`arXiv:2410.11107`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, corollaries, and counterexamples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2410_11107`.

- **Covered mathematical content**:
  - Discrete-time polytopic linear time-varying (LTV) stochastic dynamics with unbounded i.i.d. Gaussian disturbances, polytopic state and input chance constraints, quadratic tracking cost, and finite-horizon Covariance Steering SMPC (CS-SMPC) (`Defs.lean`).
  - Linear Gaussian projections, affine state-feedback Gaussian pushforwards, deterministic quantile reformulation of half-space chance constraints, and covariance Loewner monotonicity (`GaussianChance.lean`).
  - Sufficient conditions for recursive feasibility under static initialization (`thm:sufficient_conditions_recursive_feasibility`), vertex LMI terminal covariance synthesis (`lem:terminal_covariance`), maximal robust controlled invariant terminal mean sets (`thm:terminal_constraints`), an explicit quantifier-order counterexample for vertex-wise vs. parameter-uniform policies, and two adjusted formulations (`RecursiveFeasibility.lean`).
  - Closed-loop marginal chance constraint satisfaction under static initialization (`thm:closed-loop_constraint_satisfaction`), joint polytopic chance constraint bounds via Boole's inequality (`eq:chance_const_bool`), and pathwise recursive feasibility and reconditioned chance constraint satisfaction under dynamic reinitialization (`eq:chance_const_recond`, `ClosedLoopChance.lean`).
  - Equivalence between affine state feedback and causal disturbance feedback (`thm:equivalant_control`, part 1) and convexity of the lifted objective and SOCP/LMI feasible set (`thm:equivalant_control`, part 2, `ConvexFormulation.lean`).
  - The curvilinear kinematic bicycle model, its small-angle lateral linearization, Euler-discretized LTV parameter matrices, 4-vertex polytopic hull inclusion, and non-vacuity checks (`VehicleExample.lean`).
- **Numerical simulations**: Empirical Monte Carlo simulation trajectories and trial counts (Section 4 numerical plots and summary table) are simulation outputs rather than formal theorems and are outside the theorem scope.
- **Discrepancies**: See `## Formalization Notes` for two formalization notes regarding quantifier order between `thm:sufficient_conditions_recursive_feasibility` and `thm:terminal_constraints` and an index typo in `eq:aux_var_parameterization`.

## Module Map

- `Papers/arxiv_2410_11107.lean` — Root re-export module for `Papers.arxiv_2410_11107`.
- `Papers/arxiv_2410_11107/Defs.lean` — Core system, polytope, cost, moment propagation, CS-SMPC feasibility, SDP LMI, and invariant set definitions.
- `Papers/arxiv_2410_11107/GaussianChance.lean` — Gaussian linear projection, affine pushforward, quantile chance-constraint equivalence, and covariance monotonicity.
- `Papers/arxiv_2410_11107/RecursiveFeasibility.lean` — Theorem 1 (`thm:sufficient_conditions_recursive_feasibility`), Lemma 1 (`lem:terminal_covariance`), Theorem 2 (`thm:terminal_constraints`), counterexample, and adjusted formulations.
- `Papers/arxiv_2410_11107/ClosedLoopChance.lean` — Theorem 3 (`thm:closed-loop_constraint_satisfaction`), Corollary 1 (`eq:chance_const_bool`), and Corollary 2 (`eq:chance_const_recond`).
- `Papers/arxiv_2410_11107/ConvexFormulation.lean` — Theorem 4 (`thm:equivalant_control`): causal disturbance-feedback representation and convexity of the lifted objective and feasible set.
- `Papers/arxiv_2410_11107/VehicleExample.lean` — Kinematic bicycle model linearization, Euler discretization, 4-vertex convex hull inclusion, and non-degenerate LTV witness.
