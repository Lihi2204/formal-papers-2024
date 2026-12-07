# Formalization of *Robust Optimal Contribution Selection* (`arXiv:2412.02888v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations refer to `paper.tex` (`arXiv:2412.02888v1`, 2024-12-03).

### 1. Section 2.3 (*Example solution*): 1D Objective Domain and Constant Term (`paper.tex` line 369)

- **Source statement**: After substituting $w_3 = 0.5$ and $w_2 = 0.5 - w_1$ with box constraints $0 \leq w \leq 1$ into the three-candidate example ($\lambda = 0.1$, $\kappa = 1$), Section 2.3 (`paper.tex`, line 369) writes the simplified univariate maximization problem as
  $$\max_{0 \leq w_1 \leq 1} \left( -0.1 w_1^2 - 0.95 w_1 + 1.475 - \sqrt{\frac{37}{9} w_1^2 - 4 w_1 + 1.25 w_1} \right).$$
- **Note**:
  1. **Domain bound**: Since $w_2 = 0.5 - w_1 \geq 0$ is required by the candidate lower bound $l_2 = 0$, the exact feasible interval is $0 \leq w_1 \leq 0.5$ (as written one line earlier on `paper.tex` line 349), whereas $w_1 \in (0.5, 1]$ gives negative contributions $w_2 < 0$.
  2. **Radicand constant term**: The quadratic form $\begin{bmatrix} w_1 & 0.5 - w_1 & 0.5 \end{bmatrix} \operatorname{diag}(1/9, 4, 1) \begin{bmatrix} w_1 & 0.5 - w_1 & 0.5 \end{bmatrix}^T$ expands to $\frac{37}{9} w_1^2 - 4 w_1 + \frac{5}{4}$, with constant term $1.25$ rather than $1.25 w_1$. With the printed term $1.25 w_1$, the expression inside the square root is negative throughout $(0, 99/148)$.
- **Formalized counterexamples and repair (`Papers/arxiv_2412_02888/ToyExample.lean`)**:
  - `toy_erratum_line369_interval_infeasible`: proves `¬ IsBoxFeasible toyLower toyUpper ![1, 1 / 2 - 1, 1 / 2]`.
  - `toy_erratum_line369_radicand_neg`: proves $(37/9)(1/3)^2 - 4(1/3) + (5/4)(1/3) < 0$ at the feasible point $w_1 = 1/3 \in [0, 1/2]$.
  - `toyFeasible_iff`, `toy_robust_obj_1d_eq`, and `toy_radicand_pos`: prove the exact feasible interval $w_1 \in [0, 1/2]$, the repaired univariate expression $-(1/10) t^2 - (19/20) t + 59/40 - \sqrt{(37/9) t^2 - 4t + 5/4}$, and strict positivity of the repaired radicand for all $t \in \mathbb{R}$. Note that the paper's subsequent numerical maximizer $w \approx [0.3359, 0.1641, 0.5]^T$ matches the repaired expression (`toyApproxRobustW_obj_bounds`).

### 2. Section 2.3 (*Example solution*): Inner Minimizer and Worst-Case Value at $[0, 0.5, 0.5]^T$ (`paper.tex` lines 376–384)

- **Source statement**: Evaluating the inner problem at the non-robust solution $\vec{w} = [0, 0.5, 0.5]^T$, Section 2.3 (`paper.tex`, lines 380 and 384) writes:
  "Since $\mu_1$ is not in the objective, we may set its value as high as possible to meet the constraint, ultimately giving $\vec{\mu} = \begin{bmatrix} 4/3 & 0 & 0 \end{bmatrix}^T$. With this though, since $\vec{w}^T \vec{\mu} = 0$, the objective value of the outer problem now drops to $-0.025$."
- **Note**:
  1. The vector $\vec{\mu} = [4/3, 0, 0]^T$ lies strictly outside the quadratic uncertainty ellipsoid $U_{\vec{\mu}} = \{\vec{\mu} : 9(\mu_1 - 1)^2 + \frac{1}{4}(\mu_2 - 2)^2 + (\mu_3 - 1)^2 \leq 1\}$: substituting $\vec{\mu} = [4/3, 0, 0]^T$ gives $9(1/3)^2 + \frac{1}{4}(-2)^2 + (-1)^2 = 1 + 1 + 1 = 3 > 1$.
  2. By the paper's own closed-form inner solution (`eq:RobKKT5`), the unique inner minimizer over $U_{\vec{\mu}}$ for $\vec{w} = [0, 1/2, 1/2]^T$ is $\vec{\mu}^* = [1, 2 - 2/\sqrt{5/4}, 1 - 1/(2\sqrt{5/4})]^T \approx [1, 0.2111, 0.5528]^T$, yielding $\vec{w}^T \vec{\mu}^* = 3/2 - \sqrt{5/4} \approx 0.3820$ and worst-case outer objective $59/40 - \sqrt{5/4} \approx 0.3570 > 0.35$ (rather than $-0.025$).
- **Formalized counterexamples and repair (`Papers/arxiv_2412_02888/ToyExample.lean`)**:
  - `toy_erratum_bad_mu_not_mem`: proves `(![4 / 3, 0, 0] : Fin 3 → ℝ) ∉ uncertaintySet toyMuBar toyOmega 1`.
  - `toy_true_inner_min_at_nonRobust`: proves `innerMinimizer toyMuBar toyOmega 1 toyNonRobustW = ![1, 2 - 2 / Real.sqrt (5 / 4), 1 - (1 / 2) / Real.sqrt (5 / 4)]` and verifies `IsLeast` with minimum `3 / 2 - Real.sqrt (5 / 4)`.
  - `toy_true_worst_case_at_nonRobust` and `toyApproxRobustW_beats_nonRobust`: prove the exact true worst-case outer objective $59/40 - \sqrt{5/4} > 7/20$ and confirm that the approximate robust solution `[0.3359, 0.1641, 0.5]` still strictly improves on this repaired worst-case value.

### Minor Typographical Note (No Mathematical Impact)

- In Section 1 (`paper.tex`, line 104), the prose prints $\sum_{i \in \mathcal{S}} w_i = \frac{1}{2}$ twice instead of $\sum_{i \in \mathcal{S}} w_i = \frac{1}{2}$ and $\sum_{i \in \mathcal{D}} w_i = \frac{1}{2}$, whereas the displayed equations (`eq:ocs-dual-objective` and `eq:ocs-single-objective`) immediately following use $\mathcal{S}$ and $\mathcal{D}$. This is formalized directly from `eq:ocs-dual-objective` via `IsSireDamFeasible`.

## Source & Attribution

- **Title**: *Robust Optimal Contribution Selection*
- **Author(s)**: Josh Fogg, Jaime Ortiz, Ivan Pocrnić, J. A. Julian Hall, Gregor Gorjanc
- **Copyright**: Copyright © 2024 Josh Fogg, Jaime Ortiz, Ivan Pocrnić, J. A. Julian Hall, Gregor Gorjanc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.02888 (`arXiv:2412.02888v1`, 2024-12-03); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical formulations, equivalence theorems, concavity and uniqueness results, cutting-plane guarantees, and Section 2.1/2.3 worked cohort analysis from Sections 1–4 of `arXiv:2412.02888v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

- **Formalized (Sections 1–4)**:
  - Section 1: Standard dual-objective Pareto efficiency, penalized single-objective scalarization, `0/1` sire/dam equality representation, convexity and compactness of the feasible polytope, and standard QP/KKT equivalence.
  - Section 2 & 2.2: Quadratic uncertainty ellipsoid, inner worst-case breeding-value problem, inner KKT existence/uniqueness/sufficiency, Cauchy–Schwarz closed-form reduction, exact outer square-root reformulation, `κ = 0` reduction, concavity/strict concavity, and existence and uniqueness of the robust OCS optimum.
  - Section 3: Direct second-order cone (SOCP) reformulation via `ProperCone.secondOrderCone` and epigraphic equivalence with the square-root problem.
  - Section 4: SQP tangent-plane gradient away from the origin, global underestimator soundness, block QP reduction on `ι ⊕ Unit`, outer-approximation monotonicity under `Fin.snoc`, strict cut separation, and gap-tolerance optimality certificates.
  - Sections 2.1 & 2.3: Three-candidate cohort instantiations, coordinate projection bounds, exclusion of the simultaneous worst-case corner, non-robust optimum, verified robust objective improvement, and Lean counterexamples/repairs for two Section 2.3 discrepancies (detailed in `## Formalization Notes`).
- **Omitted (Sections 5–7)**:
  - Python implementation details (`robustocs`, `gurobipy`, `highspy`), AlphaSimR breeding simulations, empirical solver timing benchmarks (Table 1), conclusion, and acknowledgements are software/empirical engineering material outside the mathematical formalization.

## Module Overview

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`eq:ocs-dual-objective`, `eq:ocs-single-objective`, `eq:ocs-standard-form`) | `Papers/arxiv_2412_02888/StandardOCS.lean` | `IsBoxFeasible`, `IsSireDamFeasible`, `sireDamMatrix`, `IsOCSFeasible`, `ocsDualObj`, `ocsObj`, `IsOCSOptimal`, `isEfficient_ocsDualObj_of_isOCSOptimal`, `isOCSOptimal_iff_isQPPrimalOpt`, `existsUnique_isOCSOptimal_of_posDef`, `isOCSOptimal_iff_exists_isQPKKT` |
| Sections 2, 2.2, 3 (`eq:rocs-inner-problem`, `eq:RobKKT1`–`eq:RobKKT5`, `eq:robust-ocs-sqrt`, `eq:robust-ocs-conic`) | `Papers/arxiv_2412_02888/RobustReformulation.lean` | `uncertaintySet`, `mem_uncertaintySet_iff_mem_quadraticEllipsoid`, `InnerKKT`, `innerMinimizer`, `isLeast_inner_uncertaintySet`, `innerKKT_innerMinimizer`, `eq_innerMinimizer_of_innerKKT`, `isLeast_inner_of_innerKKT`, `robustOcsSqrtObj`, `bilevelObj_eq_robustOcsSqrtObj`, `strictConcaveOn_robustOcsSqrtObj`, `existsUnique_isRobustOCSOptimal`, `conicObj`, `IsConicFeasible`, `isConicFeasible_iff_mem_secondOrderCone`, `isRobustOCSOptimal_iff_isConicOptimal` |
| Section 4 (`sect:SQP`, `eq:robust-ocs-sqp`) | `Papers/arxiv_2412_02888/SQPCuttingPlanes.lean` | `sqpPlaneGrad`, `hasGradientAt_sqrt_quadForm`, `sqpPlaneGrad_dotProduct_le_sqrt`, `IsSQPFeasible`, `IsSQPOptimal`, `posSemidef_sqpQPHessian`, `isSQPOptimal_iff_isQPPrimalOpt`, `isSQPFeasible_of_isConicFeasible`, `robustOcsSqrtObj_le_sqpOpt`, `sqpOpt_antitone_snoc`, `not_isSQPFeasible_snoc_of_lt_sqrt`, `isRobustOCSOptimal_of_isSQPOptimal_zero_gap`, `robustOcsSqrtObj_sub_le_of_isSQPOptimal_gap` |
| Sections 2.1, 2.3 (`sec:example-intuition`) | `Papers/arxiv_2412_02888/ToyExample.lean` | `toyMuBar`, `toyOmega`, `toySigma`, `toySires`, `toyDams`, `toyNonRobustW`, `toyApproxRobustW`, `toyFeasible_iff`, `isOCSOptimal_toyNonRobustW`, `toy_robust_obj_1d_eq`, `toy_erratum_line369_interval_infeasible`, `toy_erratum_line369_radicand_neg`, `toy_erratum_bad_mu_not_mem`, `toy_true_inner_min_at_nonRobust`, `toy_true_worst_case_at_nonRobust`, `existsUnique_toyRobustOpt`, `toyApproxRobustW_beats_nonRobust` |
| Umbrella re-export | `Papers/arxiv_2412_02888.lean` | Re-exports all four modules |
