# Multicriteria Adjustable Regret Robust Optimization for Building Energy Supply Design

Formalization in Lean 4 of `arXiv:2407.17833` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with supporting polyhedral and bilinear vertex foundations in `PaperLib.Optimization.LinearProgramming`.

## Formalization Notes

The notes below record three mathematical discrepancies identified while formalizing `arXiv:2407.17833` (*"Multicriteria Adjustable Regret Robust Optimization for Building Energy Supply Design"* by Elisabeth Halser, Elisabeth Finhold, Neele Leithäuser, Tobias Seidel, and Karl-Heinz Küfer) against `paper.tex`. All counterexamples and amended formulations are verified in Lean under standard Lean axioms.

---

### 1. Missing Second-Stage Nonnegativity Constraint $\mathbf{y}_l \geq 0$ in $MP^{C\&CG}(k)$

- **Source location**: `paper.tex`, Appendix B.2 (Algorithm Formulation), lines 735–741:
  $$MP^{C\&CG}(k): \; \min_{x, \eta, y_1, \dots, y_k} c^T x + \eta \quad \text{s.t.} \quad \eta \geq p_l^T A y_l - c^T x_l^* - p_l^T A y_l^* \; (\forall l \leq k), \quad Bx + C y_l \geq d \; (\forall l \leq k), \quad Gx \geq h, \quad x \geq 0, \, \eta \in \mathbb{R}.$$
- **Note**: Unlike the primal three-stage problem in Appendix B.1 (line 662) and the CG master problem $MP^{CG}(k)$ (lines 729–733), the displayed C&CG master problem $MP^{C\&CG}(k)$ omits the nonnegativity constraint $y_l \geq 0$ on the recourse variables $y_0, \dots, y_k \in \mathbb{R}^{n_y}$. Without $y_l \geq 0$, a negative component of $y_l$ can compensate for another component in $Bx + Cy_l \geq d$ while driving $p_l^T A y_l \to -\infty$, making $MP^{C\&CG}(0)$ unbounded below even when the full problem has relatively complete recourse, bounded subproblems, and a finite global optimum.
- **Lean counterexample**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2407_17833/ErrataCounterexamples.lean), `ccgCounterLP` (`nx = 1, np = 1, ny = 2`) has $c = [1]$, $d = [1]$, $p \in [1, 2]$, $A = [1 \;\; 2]$, $B = [1]$, $C = [1 \;\; 1]$, $G = [1]$, $h = [1]$. Theorem `erratum_ccg_missing_recourse_nonnegativity_counterexample` proves that `ccgCounterLP` satisfies `HasRelativelyCompleteRecourse`, subproblem boundedness for every $x$, and `epigraphOptVal = 0`, yet for $v_0 = (0, 1, 1, (0, 0)) \in S$ and every $M \in \mathbb{R}$, taking $x = [1]$, $y = [3t, -2t]$ with $t = \max(1 - M, 1)$, and $\eta = -t - 1$ satisfies $Bx + Cy = [1 + t] \geq [1]$, $\eta \geq p_0^T A y - c^T x_0^* - p_0^T A y_0^*$, and $c^T x + \eta = -t < M$.
- **Formalized statement**: Include $y_l \geq 0$ ($\forall l \leq k$) in $MP^{C\&CG}(k)$, as formalized in `MinimaxRegretLP.IsCCGMasterFeasible` in [`Convergence.lean`](Papers/arxiv_2407_17833/Convergence.lean) and proved convergent in `ccg_finite_termination_and_step_bound`.

---

### 2. Returned Iterate $x_k$ vs. Best Incumbent $x_{\text{inc}}$ in Algorithm 1 and Theorem 1

- **Source location**: `paper.tex`, Appendix B.2–B.3, Algorithm 1 (lines 748–765) and Theorem 1 (lines 772–774).
- **Note**: Algorithm 1 initializes $lb = -\infty$, $ub = +\infty$, updates $lb \gets \max\{lb, c^T x_k + \eta_k\}$ and $ub \gets \min\{ub, c^T x_k + sp(x_k)\}$ inside the `while` loop ($ub - lb > \varepsilon$), and returns the *last computed iterate* $x_k$ upon exit, while Theorem 1 states that *"The difference between the returned solution and the global optimal solution is at most $\varepsilon$."* Because $ub$ is a running minimum of $c^T x_j + sp(x_j)$ over $0 \leq j \leq k$ rather than the objective value $c^T x_k + sp(x_k)$ at the final iterate $x_k$, loop termination $ub_k - lb_k \leq \varepsilon$ implies $c^T x_{\text{inc}(k)} + sp(x_{\text{inc}(k)}) \leq \text{opt} + \varepsilon$ for an incumbent index $\text{inc}(k) \leq k$ attaining $ub_k$, whereas the final iterate $x_k$ itself need not be $\varepsilon$-optimal when $c^T x_k + \eta_k$ raises $lb_k$ to meet a previously recorded $ub_{k-1}$.
- **Lean counterexample**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2407_17833/ErrataCounterexamples.lean), `cgCounterLP` (`nx = 2, np = 1, ny = 1`) has feasible first-stage simplex $x_0 + x_1 = 1$, $x \geq 0$, zero first-stage cost $c = [0, 0]$, and total objective `totalObj x = 1 - x 0` (so `epigraphOptVal = 0` at $x = [1, 0]$). Theorem `erratum_cg_last_iterate_not_eps_optimal_counterexample` exhibits a valid CG execution sequence `IsCGSequence cgCounterLP 0 x η v lb ub inc` with $x_0 = [1, 0]$ ($ub_0 = 0$, $lb_0 = -1$, gap $1 > 0$) and $x_1 = [0, 1]$ ($lb_1 = 0$, $ub_1 = 0$, gap $0 \leq 0$), where the last iterate $x_1 = [0, 1]$ has `totalObj (x 1) = 1`, whereas the incumbent `x (inc 1) = x 0 = [1, 0]` has `totalObj (x (inc 1)) = 0`.
- **Formalized statement**: Track and return the incumbent solution $x_{\text{inc}(k)} \in \arg\min_{0 \leq j \leq k} (c^T x_j + sp(x_j))$ attaining $ub_k$, as formalized in `IsCGSequence` / `IsCCGSequence` and proved in `cg_finite_termination_and_eps_optimal` and `ccg_finite_termination_and_step_bound` in [`Convergence.lean`](Papers/arxiv_2407_17833/Convergence.lean) (along with `cg_last_iterate_eps_optimal_of_eq_ub` when $c^T x_k + sp(x_k) = ub_k$).

---

### 3. Extraneous Benchmark Carbon Constraint $co_2(\mathbf{d}^*, \mathbf{s}^*) \leq c$ in Display $(P(\alpha, c))$

- **Source location**: `paper.tex`, Section 3 (Solution Strategy), display $(P(\alpha, c))$, lines 314–326 (specifically line 322: $co_2(\mathbf{d}^*, \mathbf{s}^*) \leq c$).
- **Note**: In Section 2 (lines 291–293), cost regret is defined against all feasible design-control pairs without a carbon bound:
  $$costregret^p(\mathbf{d}, \mathbf{s}) := costs^p(\mathbf{d}, \mathbf{s}) - \min_{(\mathbf{d}^*, \mathbf{s}^*)} \{costs^p(\mathbf{d}^*, \mathbf{s}^*) \mid A\mathbf{d}^* + B\mathbf{s}^* \leq e\}.$$
  Section 4.4 (lines 521–527) explicitly confirms that $(P(\alpha, c))$ compares against all available designs and controls, and introduces a modified problem only later by adding $co_2(\mathbf{d}^*, \mathbf{s}^*) \leq c$ and $co_2^{inv}(\mathbf{d}^*) \leq c$ to $(P(\alpha, c))$. Including $co_2(\mathbf{d}^*, \mathbf{s}^*) \leq c$ inside the constraint block of display $(P(\alpha, c))$ at line 322 restricts the hindsight benchmark $(\mathbf{d}^*, \mathbf{s}^*)$ to carbon-feasible pairs, turning $(P(\alpha, c))$ into the carbon-constrained benchmark problem `optCarbonRegretVal` rather than the scalarized $\varepsilon$-constraint problem `optRegretVal` of $(P(\alpha))$.
- **Lean counterexample**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2407_17833/ErrataCounterexamples.lean), `regretBenchmarkProblem` models a system where clean operation $s_0$ incurs cost $p_0 \in [1/2, 3/2]$ with zero emissions while unconstrained operation $s_1$ has zero cost and emissions $2 s_1$. Theorem `erratum_constraint_maro_benchmark_leakage_counterexample` proves that at $c = 1 > 0$ and $\alpha = 1/2$, `regretBenchmarkProblem` satisfies `HasRelativelyCompleteRecourse`, the scalarized $\varepsilon$-constraint problem has `optRegretVal = 3 / 4`, and imposing $co_2(\mathbf{d}^*, \mathbf{s}^*) \leq c$ reduces the optimal value to `optCarbonRegretVal = 0 < 3 / 4`.
- **Formalized statement**: Omit $co_2(\mathbf{d}^*, \mathbf{s}^*) \leq c$ from $(P(\alpha, c))$ (as formalized in `secondStageRegret`, `worstCaseRegret`, and `optRegretVal` in [`Model.lean`](Papers/arxiv_2407_17833/Model.lean)), reserving carbon restrictions on $(\mathbf{d}^*, \mathbf{s}^*)$ exclusively for the modified carbon-constrained benchmark formulation (`secondStageCarbonRegret`, `worstCaseCarbonRegret`, `optCarbonRegretVal`).

## Source & Attribution

- **Title**: *Multicriteria Adjustable Regret Robust Optimization for Building Energy Supply Design*
- **Author(s)**: Elisabeth Halser, Elisabeth Finhold, Neele Leithäuser, Tobias Seidel, Karl-Heinz Küfer
- **Copyright**: Copyright © 2024 Elisabeth Halser, Elisabeth Finhold, Neele Leithäuser, Tobias Seidel, Karl-Heinz Küfer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17833 (`arXiv:2407.17833`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: Every mathematical definition, optimization formulation, comparative statics property, second-stage duality theorem, bilinear polyhedral vertex attainment result, Constraint Generation (CG) and Column-and-Constraint Generation (C&CG) finite convergence theorem (for both continuous and mixed-integer first-stage variables), and detailed building energy supply linear program with constructive relatively complete recourse via dummy heating and cooling generators in `paper.tex` (`arXiv:2407.17833`). Numerical Gurobi/MATLAB solver experiments on historical German price data (Section 4) are empirical computations outside formal proof scope, supplemented by exact Lean algebraic instances on a coupled `2 × 2` minimax regret LP and a 2-converter, 2-step, 2-day building energy supply plant.
- **Source discrepancies**: Three statement/algorithm discrepancies identified during formalization (missing recourse nonnegativity $y_l \geq 0$ in $MP^{C\&CG}(k)$, last-iterate vs. incumbent $\varepsilon$-optimality in Algorithm 1 / Theorem 1, and the benchmark carbon constraint $co_2(\mathbf{d}^*, \mathbf{s}^*) \leq c$ in display $(P(\alpha, c))$) are documented with explicit Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Module | Source Section (`paper.tex`) | Key Definitions & Theorems |
| --- | --- | --- |
| [`Papers.arxiv_2407_17833`](Papers/arxiv_2407_17833/Umbrella.lean) | All sections | Re-exports all modules and states `arxiv_2407_17833_main_results` |
| [`Model`](Papers/arxiv_2407_17833/Model.lean) | Sections 2–3 ($(P(\alpha))$, $(P(\alpha, c))$) | `TwoStageEnergyProblem`, `costRegret`, `carbonConstrainedRegret`, `IsConstraintMAROOpt`, `exists_control_le_optRegretVal_of_isConstraintMAROOpt`, `isWeaklyEfficient_pair_of_isConstraintMAROOpt`, `isEfficient_of_unique_isConstraintMAROOpt` |
| [`Monotonicity`](Papers/arxiv_2407_17833/Monotonicity.lean) | Sections 3–4 (trade-offs & modified benchmark) | `optRegretVal_antitone_carbon`, `optRegretVal_mono_alpha`, `optCarbonRegretVal_mono_alpha`, `optCarbonRegretVal_le_optRegretVal`, `isMinOn_co2_and_carbonRegret_of_unique_feasible` |
| [`Algorithm`](Papers/arxiv_2407_17833/Algorithm.lean) | Appendices B.1–B.2 (primal and dualized formulations, $SP(x)$, Konno vertex theorem) | `MinimaxRegretLP`, `primalMinimax_eq_reformulated`, `secondStage_weak_duality`, `secondStage_strong_duality`, `exists_extremePoint_isMaxOn_subproblem`, `isEpigraphFeasible_iff_forall_extremePoint`, `totalObj_eq_threeStageMinimaxRegret` |
| [`Convergence`](Papers/arxiv_2407_17833/Convergence.lean) | Appendix B.2–B.3 ($MP^{CG}(k)$, $MP^{C\&CG}(k)$, Algorithm 1, Theorem 1, Remarks 2–3) | `IsCGMasterOptimal`, `IsCCGMasterOptimal`, `cg_finite_termination_and_eps_optimal`, `ccg_finite_termination_and_step_bound`, `cg_ccg_mixedInteger_finite_termination` |
| [`EnergyPlant`](Papers/arxiv_2407_17833/EnergyPlant.lean) | Section 4.2 (Table 2) & Appendix A (Problem Formulations) | `boxUncertaintySet`, `boxUncertaintySet_eq_polyhedron`, `caseStudyNominalPrices`, `BuildingEnergyPlant`, `dummyRecourseControl`, `energyPlant_relativelyCompleteRecourse` |
| [`EnergyEmbedding`](Papers/arxiv_2407_17833/EnergyEmbedding.lean) | Appendix A & Section 3 (LP embedding & dummy recourse transfer) | `BuildingEnergyPlant.toTwoStageEnergyProblem`, `isPairFeasible_toTwoStageEnergyProblem_iff`, `recourse_toTwoStageEnergyProblem`, `hasRelativelyCompleteRecourse_toReducedTwoStageEnergyProblem` |
| [`SamplePlant`](Papers/arxiv_2407_17833/SamplePlant.lean) | Section 4 & Appendix A (2-converter, 2-step, 2-day plant instantiation) | `caseStudySamplePlant`, `caseStudySampleDesign`, `caseStudySampleControl`, `caseStudySample_joint_nonvacuity` |
| [`CoupledRegretInstance`](Papers/arxiv_2407_17833/CoupledRegretInstance.lean) | Section 3.2 & Appendix B (coupled `2 × 2` minimax regret LP & CG/C&CG trace) | `coupledMinimaxRegretLP`, `coupledMinimaxRegretLP_epigraphOptVal`, `exists_coupled_cg_and_ccg_sequences` |
| [`ErrataCounterexamples`](Papers/arxiv_2407_17833/ErrataCounterexamples.lean) | Sections 3–4 & Appendix B (formal counterexamples for `## Formalization Notes`) | `ccgCounterLP`, `erratum_ccg_missing_recourse_nonnegativity_counterexample`, `cgCounterLP`, `erratum_cg_last_iterate_not_eps_optimal_counterexample`, `regretBenchmarkProblem`, `erratum_constraint_maro_benchmark_leakage_counterexample` |
