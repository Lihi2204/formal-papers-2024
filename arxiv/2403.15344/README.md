# Regret Minimization in Scalar, Static, Non-linear Optimization Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical definitions, intermediate lemmas, main optimality theorems, proofs, and analytical examples from:

> Ying Wang, Mirko Pasquini, Kévin Colin, and Håkan Hjalmarsson, *Regret Minimization in Scalar, Static, Non-linear Optimization Problems* (`arXiv:2403.15344v2`, compiled from `main_cdc_latex.tex`).

## Formalization Notes

The following notes record minor mathematical discrepancies identified between the compiled LaTeX source (`main_cdc_latex.tex`, `arXiv:2403.15344v2`) and the formalized statements, together with their resolutions and compiling counterexamples.

### 1. Weak vs. Strict Inequality in Approximate Fisher Information (Section III-B, unnumbered display after Assumption 2)

- **Source statement**: Under Assumption 2 (Section III-B, `main_cdc_latex.tex`, lines 391–394), which states that $\mathcal{I}$ is monotonically increasing (non-decreasing) in its second argument, the unnumbered display inequality immediately following Assumption 2 (line 397) writes the strict inequality
  $$\tilde{\mathbb{I}}_t = \mathbb{I}_0 + \sum_{s=1}^t \mathcal{I}(x_s, \mathbb{I}_{s-1}^{-1}) > \mathbb{I}_0 + \sum_{s=1}^t \mathcal{I}(x_s, 0).$$
- **Note**: When $\mathcal{I}(x, v)$ is non-decreasing in $v$ without being strictly increasing (for instance, $\mathcal{I}(x, v) = x$, or at $t = 0$), equality holds rather than strict inequality.
- **Counterexample & resolution**: Formalized in `Papers.arxiv_2403_15344.erratum_eq14_strict_ineq_counterexample` (`QuadraticExample.lean`), taking $\mathcal{I}(x, v) = x$, $x_0 = 0$, $v_0 = 1$, and $\mathbb{I}_0 = 1$. The weak inequality $\mathbb{I}_0 + \sum_{s=1}^t \mathcal{I}(x_s, 0) \le \tilde{\mathbb{I}}_t$ holds unconditionally (`approxFisherInfo_ge_zero_second_arg` in `RegretAndFisher.lean`) and suffices for the regret upper bound `approxRegret_le_regretUpperBound` (eq. (15)).

### 2. Weak vs. Strict KKT Multiplier Inequality When $i'(x_1^*) = 0$ (Appendix B, unnumbered display)

- **Source statement**: In Appendix B (`main_cdc_latex.tex`, line 809), the unnumbered display inequality comparing the KKT multipliers asserts the strict inequality
  $$1 - \sum_{t=k}^{T-1} \frac{i'(x_k^*)}{[i_0 + \sum_{s=1}^t i(x_s^*)]^2} > 1 - \sum_{t=1}^{T-1} \frac{i'(x_1^*)}{[i_0 + \sum_{s=1}^t i(x_s^*)]^2}$$
  for all $k \ge 2$ (equivalently $\lambda_k^* > \lambda_1^*$) under the hypotheses of Theorem 1.
- **Note**: When $i'(x_1^*) = 0$ (which occurs for constant non-negative convex functions such as $i(x) = 1$, or at $u_0^* = 0, x_1^* = 0$ in Example 1), monotonicity gives $0 \le i'(x_k^*) \le i'(x_1^*) = 0$, so both sides equal $1$ ($\lambda_k^* = \lambda_1^* = 1$) and strict inequality fails.
- **Counterexample & resolution**: Formalized in `Papers.arxiv_2403_15344.erratum_eq22_strict_ineq_counterexample` (`QuadraticExample.lean`), taking $i(x) = 1$, $T = 3$, $i_0 = 1$, and $x^* = 0$. In the proof of `optimal_excitation_lazy_or_immediate` (`OptimalExploration.lean`), splitting into $i'(x_1^*) = 0$ (giving $\lambda_k^* = 1 > 0$) and $i'(x_1^*) > 0$ (giving $\lambda_k^* > \lambda_1^* \ge 0$) establishes $\lambda_k^* > 0$ in all cases, preserving Theorem 1 without additional assumptions.

## Source & Attribution

- **Title**: *Regret Minimization in Scalar, Static, Non-linear Optimization Problems*
- **Author(s)**: Ying Wang, Mirko Pasquini, Kévin Colin, Håkan Hjalmarsson
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2403.15344 (`arXiv:2403.15344v2`); arXiv math.OC (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2403_15344`.

- **Formalized mathematical content**:
  - Problem formulation (Section II): optimal policy map (`IsOptimalInputMap`, eqs. (1) and (3)), certainty-equivalence plus exploration input decomposition, and expected cumulative regret (`expectedCumulativeRegret`, eq. (4)).
  - Quadratic Taylor regret approximation (Section III-A): stationary Taylor increment (`quadraticTaylorIncrement_zero_grad`), scaled quadratic regret (`scaledApproxRegret`), and expectation decoupling (`integral_quadraticTaylorIncrement_eq`, eq. (7)) under independence of exploration perturbations and estimation errors.
  - Gaussian score and Fisher information (Section III-B, Appendix A): score identity `-p_e'(e)/p_e(e) = e / v` (`gaussianNoiseScore_eq_div_variance`), cross-term orthogonal cancellation (`expected_sq_score_eq_fisherInfo_increment`), and cumulative Fisher information (`fisherInfo`, eq. (8)).
  - Incremental information assumptions and regret upper bound (Section III-B, Assumption 2): `SatisfiesIncrementalInfoAssumptions`, approximate Fisher information (`approxFisherInfo`, eq. (13)), monotonicity bound (`approxRegret_le_regretUpperBound`, eq. (15)), terminal variance elimination (`regretUpperBound_zero_last_le`), and reduced objective form (`regretUpperBound_eq_reduced`, eq. (16)). Assumption 1 (unbiased and efficient estimator attaining the Cramér–Rao bound) is an idealized modeling assumption motivating the inverse-Fisher-information model.
  - Optimal exploration structure (Section IV, Appendix B): lazy vs. immediate excitation families (`IsLazyExcitation`, `IsImmediateExcitation`, Definition 1), compactness-based existence of global minimizers (`exists_isMinOn_explorationObjective`, eq. (17)), antitone ordering of optimal exploration variances (`optimal_excitation_antitone`, Lemma 1), Karush–Kuhn–Tucker first-order optimality conditions (`kkt_necessity_explorationObjective`, eqs. (22)–(24)), and the main optimality dichotomy and immediate-excitation threshold (`optimal_excitation_lazy_or_immediate`, `optimal_excitation_immediate_of_sum_gt_one`, Theorem 1, eq. (18)), requiring only right-differentiability (`HasDerivWithinAt`) on `[0, ∞)`.
  - Analytical quadratic example and witnesses (Example 1, Section V): quadratic cost and measurement model (`quadCost`, `quadOptimalInput`, `quadOutput`), fourth-moment expansions for Gaussian and binary exploration (`integral_fourth_moment_gaussian_expansion`, `integral_fourth_moment_gaussianReal`, `integral_fourth_moment_binary_expansion`), verification of Assumption 2 and Theorem 1, horizon-50 immediate-exploration witness (`benchmark_T50_immediate_witness`), lazy-exploration witness (`quad_lazy_witness`), and counterexamples to two strict-inequality steps in the source derivations.
- **Boundary**: The Monte Carlo simulation runs and empirical grid search tables in Section V-B–D (Table I, Figs. 2–3) are numerical experiments illustrating the analytical results and are outside the formal theorem scope; the analytical information functions and threshold conditions of Section V-A–C are formalized and verified.

## Module Overview

- [`Papers/arxiv_2403_15344.lean`](Papers/arxiv_2403_15344/): Root umbrella importing all modules below.
- [`Papers/arxiv_2403_15344/RegretAndFisher.lean`](Papers/arxiv_2403_15344/RegretAndFisher.lean): Cumulative regret, Taylor approximation decoupling, Gaussian noise score, Fisher information expectation identity, Assumption 2, and the regret upper bound.
- [`Papers/arxiv_2403_15344/OptimalExploration.lean`](Papers/arxiv_2403_15344/OptimalExploration.lean): Excitation families, minimizer existence, antitone variance ordering, KKT optimality conditions, and Theorem 1.
- [`Papers/arxiv_2403_15344/QuadraticExample.lean`](Papers/arxiv_2403_15344/QuadraticExample.lean): Quadratic cost/output model, fourth-moment expansions, Theorem 1 instantiations, concrete immediate/lazy witnesses, and formalization notes counterexamples.
- `## Formalization Notes`: Formalization notes on minor statement discrepancies in `arXiv:2403.15344v2`.
