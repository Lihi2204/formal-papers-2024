# On Jensen Functional, Convexity and Uniform Convexity (`arXiv:2405.15681v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two discrepancies identified while formalizing Shoshana Abramovich, *On Jensen Functional, Convexity and Uniform Convexity* (`arXiv:2405.15681v1`, `main.tex`). Both have compiling counterexamples and exact adjusted formulations in the formalization.

### 1. Remark 1 (, `main.tex`, lines 155–163): Disjunctive and Non-Unique Extremum Condition

- **Source statement**: For $p_i \ge 0$ and $q_i > 0$ ($1 \le i \le n$), Remark 1 states that if
  $$\min_{1 \le i \le n}\left(\frac{p_i}{q_i}\right) = \frac{\overline{p}_k}{\overline{q}_k}, \quad k \notin \{1, n\}, \qquad \text{or} \qquad \max_{1 \le i \le n}\left(\frac{p_i}{q_i}\right) = \frac{\overline{p}_s}{\overline{q}_s}, \quad s \notin \{1, n\},$$
  then $m^* > m$ **and** $M^* < M$, where $m = \min_i (p_i/q_i)$, $M = \max_i (p_i/q_i)$, and $m^*, M^*$ are the prefix/suffix ratio extrema of Theorem 2.
- **Note**:
  1. Using "or" rather than separate conditions for $m^* > m$ and $M^* < M$ fails: attaining $M$ at an interior index $s \notin \{1, n\}$ does not force $m^* > m$ when $m$ is attained at an endpoint.
  2. Even for a single extremum, attaining $m$ (respectively $M$) at an interior index does not imply $m^* > m$ (respectively $M^* < M$) if the extremum is simultaneously attained at an endpoint $1$ or $n$.
- **Formalized counterexample & adjusted formulation (`Papers/arxiv_2405_15681/RearrangementBounds.lean`)**:
  - `Papers.arxiv_2405_15681.remark1_counterexample` constructs $n = 3$, $\mathbf{x} = (1, 2, 3)$, $\mathbf{p} = (1/6, 1/2, 1/3)$, $\mathbf{q} = (1/3, 1/3, 1/3)$ (where $M = 3/2$ is uniquely attained at the interior index $s = 2$, yet $m^* = m = 1/2$), as well as $\mathbf{p}' = (1/6, 1/6, 2/3)$ (where $m = 1/2$ is attained at both $k = 2$ and $k = 1$, yet $m^* = m = 1/2$).
  - `Papers.arxiv_2405_15681.ratioMin_lt_rearrangedMinRatio_iff` and `Papers.arxiv_2405_15681.rearrangedMaxRatio_lt_ratioMax_iff` prove the exact necessary and sufficient characterizations (for $p_i \ge 0$, $q_i > 0$, $\sum p_i = \sum q_i = 1$):
    $$m < m^* \iff n \ge 2 \;\land\; m < \frac{\overline{p}_1}{\overline{q}_1} \;\land\; m < \frac{\overline{p}_n}{\overline{q}_n}, \qquad M^* < M \iff n \ge 2 \;\land\; \frac{\overline{p}_1}{\overline{q}_1} < M \;\land\; \frac{\overline{p}_n}{\overline{q}_n} < M.$$

### 2. Theorem 4, Equation `(2.2)` (, `main.tex`, lines 251–272): Equality $M^* = 2$ Under Endpoint Augmentation

- **Source statement**: For $\mathbf{x} \in [a, b]^n \subset I^n$, convex $f : I \to \mathbb{R}$, and $p_i \ge 0$ with $\sum_{i=1}^n p_i = 1$, Theorem 4 (, eq. `(2.2)`) and its proof (lines 270–271) assert that $M^* < 2$ and hence
  $$M^*\left(\frac{f(a) + f(b)}{2} - f\left(\frac{a+b}{2}\right)\right) < 2\left(\frac{f(a) + f(b)}{2} - f\left(\frac{a+b}{2}\right)\right)$$
  when $M^*$ is computed for the $(n + 2)$-tuple of weights $p_0 = p_{n+1} = 0$, $q_0 = q_{n+1} = 1/2$, and $q_i = 0$ ($1 \le i \le n$).
- **Note**: Because $q_1 = \dots = q_n = 0$, at prefix index $k = n$ (including $j = 0, 1, \dots, n$) we have
  $$\sum_{j=0}^n p_j = \sum_{i=1}^n p_i = 1 \qquad \text{and} \qquad \sum_{j=0}^n q_j = q_0 = \frac{1}{2},$$
  so the $k = n$ prefix ratio is $1 / (1/2) = 2$. Consequently $M^* = 2$ identically for every $n \ge 1$ and every probability vector $\mathbf{p}$, so $M^* < 2$ and the second strict inequality in `(2.2)` never hold.
- **Formalized counterexample & adjusted formulation (`Papers/arxiv_2405_15681/ConvexRefinements.lean`)**:
  - `Papers.arxiv_2405_15681.endpointAugMaxRatio_eq_two` proves $M^* = 2$ for every $n \ge 1$ and every $\mathbf{p}$ with $p_i \ge 0$ and $\sum_{i=1}^n p_i = 1$.
  - `Papers.arxiv_2405_15681.theorem4_strict_counterexample` exhibits $n = 2$, $[a, b] = [0, 1]$, $f(t) = t^2$, $\mathbf{p} = (1/2, 1/2)$, $\mathbf{x} = (0, 1)$, where $M^* = 2$ and $M^*\left(\frac{f(a)+f(b)}{2} - f\left(\frac{a+b}{2}\right)\right) = \frac{1}{2} = 2\left(\frac{f(a)+f(b)}{2} - f\left(\frac{a+b}{2}\right)\right)$.
  - `Papers.arxiv_2405_15681.jensenFunctional_lt_two_mul_midpoint_gap` proves the repaired strict outer bound
    $$J_n(f, \mathbf{x}, \mathbf{p}) < 2\left(\frac{f(a) + f(b)}{2} - f\left(\frac{a+b}{2}\right)\right)$$
    whenever $\frac{f(a) + f(b)}{2} - f\left(\frac{a+b}{2}\right) > 0$.

## Source & Attribution

- **Title**: *On Jensen Functional, Convexity and Uniform Convexity*
- **Author(s)**: Shoshana Abramovich
- **Copyright**: Copyright © 2024 Shoshana Abramovich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15681 (`arXiv:2405.15681v1`, 2024-05-22); arXiv `math.FA`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, theorems, and remarks of Shoshana Abramovich, *On Jensen Functional, Convexity and Uniform Convexity* (`arXiv:2405.15681v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. All paper-specific declarations live inside `namespace Papers.arxiv_2405_15681`, built directly over Mathlib's `ConvexOn` and `UniformConvexOn` and a reusable `PaperLib` module for discrete uniform-convexity inequalities.

Two subtle boundary claims in the source preprint (in Remark 1 and Theorem 4, eq. `(2.2)`) fail in edge cases; both are documented with explicit compiling counterexamples and exact adjusted formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2405_15681.lean`](Papers/arxiv_2405_15681/): top-level umbrella re-exporting all paper modules.
- [`Papers/arxiv_2405_15681/JensenFunctional.lean`](Papers/arxiv_2405_15681/JensenFunctional.lean):
  - `jensenFunctional`: the Jensen functional $J_n(f, \mathbf{x}, \mathbf{p}) = \sum_{i=1}^n p_i f(x_i) - f(\sum_{i=1}^n p_i x_i)$, permutation invariance (`jensenFunctional_comp_perm`), nonnegativity (`jensenFunctional_nonneg`), and two-point formula (`jensenFunctional_fin2`).
  - Theorem 1 (, eq. `(1.1)`): `jensenFunctional_ge_ratioMin_mul`, `jensenFunctional_le_ratioMax_mul`, and `jensenFunctional_bounds_of_ratio`.
- [`Papers/arxiv_2405_15681/RearrangementBounds.lean`](Papers/arxiv_2405_15681/RearrangementBounds.lean):
  - Monotone rearrangement (`rearrangementPerm`, `sortedPoints`, `rearrangedWeights`, `jensenFunctional_sortedPoints`) and prefix/suffix weight ratios $m^*$ (`rearrangedMinRatio`) and $M^*$ (`rearrangedMaxRatio`).
  - Theorem 2 (, eq. `(1.2)`): `jensenFunctional_bounds_monotone`, `jensenFunctional_ge_rearrangedMinRatio_mul`, `jensenFunctional_le_rearrangedMaxRatio_mul`, and `jensenFunctional_bounds_of_rearrangement`.
  - Remark 1: monotonicity bounds `ratioMin_le_rearrangedMinRatio` and `rearrangedMaxRatio_le_ratioMax`, exact strictness characterizations `ratioMin_lt_rearrangedMinRatio_iff` and `rearrangedMaxRatio_lt_ratioMax_iff`, and counterexample `remark1_counterexample`.
- [`Papers/arxiv_2405_15681/ConvexRefinements.lean`](Papers/arxiv_2405_15681/ConvexRefinements.lean):
  - Theorem 4 (, eqs. `(2.1)`–`(2.2)`): `jensenFunctional_le_endpointAugMaxRatio_mul_of_monotone`, `jensenFunctional_le_endpointAugMaxRatio_mul`, `endpointAugMaxRatio_le_two`, identity `endpointAugMaxRatio_eq_two`, counterexample `theorem4_strict_counterexample`, and repaired strict bound `jensenFunctional_lt_two_mul_midpoint_gap`.
  - Theorem 5 (, eq. `(2.3)`): `two_point_jensen_midpoint_bounds`.
  - Theorem 6 (, eqs. `(2.4)`–`(2.5)`): `jensenFunctional_uniform_weight_bounds` and `jensenFunctional_uniform_weight_chain`.
- [`Papers/arxiv_2405_15681/UniformConvexRefinements.lean`](Papers/arxiv_2405_15681/UniformConvexRefinements.lean):
  - Definition 1 & Remark 2: `uniformConvexOn_iff_generalized` connecting `UniformConvexOn` to generalized $\Phi$-uniform convexity.
  - Theorem 3 (, eq. `(1.3)`): `uniformConvexOn_adjacent_modulus_le_jensenFunctional`, quadratic equality `quadratic_adjacent_modulus_eq_fin2` ($n = 2$), and quadratic strictness `quadratic_adjacent_modulus_lt_fin3` ($n = 3$).
  - Remark 3 (, eqs. `(3.1)`–`(3.2)`): `uniformConvexOn_first_order_lower_bound` and `uniformConvexOn_jensen_modulus_lower_bound`.
  - Theorem 7 (, eqs. `(3.3)`–`(3.8)`): `uniformConvexOn_jensen_ratio_lower_bound`, `uniformConvexOn_jensen_ratio_upper_bound`, $n = 2$ specializations `uniformConvexOn_jensen_ratio_fin2_lower`, `uniformConvexOn_jensen_ratio_fin2_upper`, `uniformConvexOn_midpoint_fin2_lower`, `uniformConvexOn_midpoint_fin2_upper`, and quadratic equalities `quadratic_theorem7_lower_eq` and `quadratic_theorem7_upper_eq`.
  - Theorem 8 (, eq. `(3.9)`): `uniformConvexOn_jensen_ratio_adjacent_bound`.
  - Theorem 9 (, eqs. `(3.12)`–`(3.14)`) & Remark 4: `generalized_uniformConvexOn_two_point_ratio_bound`, `generalized_uniformConvexOn_two_point_midpoint_bound`, `generalized_uniformConvexOn_quarter_three_quarters_bound`, and `remark4_comparison`.
- [`PaperLib/Analysis/Convex/UniformConvexJensen.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Convex/UniformConvexJensen.lean):
  - Reusable domain library providing first-order support inequalities (`Convex.UniformConvexOn.add_fderiv_add_le`, `Convex.UniformConvexOn.add_deriv_mul_add_le`), discrete Jensen modulus lower bounds (`Convex.UniformConvexOn.sum_mul_modulus_le`, `Convex.UniformConvexOn.sum_mul_modulus_real_le`), and adjacent-difference modulus lower bounds (`Convex.UniformConvexOn.adjacent_modulus_sum_le`, `Convex.UniformConvexOn.adjacent_modulus_sum_le_of_perm`).
