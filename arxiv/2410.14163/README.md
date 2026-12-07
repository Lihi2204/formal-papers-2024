# Aggregation of Bilinear Bipartite Equality Constraints (`arXiv:2410.14163v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, observations, claims, examples, and theorems of **Santanu S Dey, Dahye Han, and Yang Wang**, *"Aggregation of Bilinear Bipartite Equality Constraints and its Application to Structural Model Updating Problem"* (`arXiv:2410.14163v1`).

## Formalization Notes

**Paper**: Santanu S Dey, Dahye Han, and Yang Wang, *"Aggregation of Bilinear Bipartite Equality Constraints and its Application to Structural Model Updating Problem"*, `arXiv:2410.14163v1` (https://arxiv.org/abs/2410.14163).

None.

## Source & Attribution

- **Title**: *Aggregation of Bilinear Bipartite Equality Constraints and its Application to Structural Model Updating Problem*
- **Author(s)**: Santanu S Dey, Dahye Han, Yang Wang
- **Copyright**: Copyright © 2024 Santanu S Dey, Dahye Han, Yang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.14163 (`arXiv:2410.14163v1`, formalized version `arXiv:2410.14163v1`, 2024-10-18); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: Covers all mathematical definitions, structural observations, worked examples, intermediate claims, and theorems in Section 1 (Equations (1)–(2) and Section 1.1 properties), Section 2 (Assumptions 1–2, Theorems 1–3, and Example 1), Section 3.1 (antitonicity of the aggregation closure with respect to the weight set), Section 5 (Observation 1 and proof of Theorem 1), Section 6 (Observation 2, Claims 1–3, and proof of Theorem 2), and Section 7 (separating-hyperplane and piecewise convex-combination proof of Theorem 3, together with dimension lifting to all $n_1, n_2 \ge 1$ with $n_1 + n_2 \ge 3$).
- **Computational benchmark boundary**: The heuristic weight-search experiments, solver timing comparisons, and branch-and-bound numerical tables on synthetic instances and 12-/16-story finite element model updating datasets in Section 3 and Appendix A are empirical evaluations rather than mathematical theorems and are outside the formalization scope.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2410_14163/Defs.lean` | Bilinear bipartite form evaluation (`bbEval`), unit box (`unitBox`), feasible set $S$ (`bbSet`), aggregated single-constraint set $S_\lambda$ (`aggSet`), aggregation closure (`aggClosure`), constraint linear independence (`ConstraintsIndependent`), convexity/inclusion/antitonicity/scaling lemmas, and coordinate-swap / zero-padding dimension-lifting theorems (`lift_one_two_infinite_agg`, `lift_one_two_agg_failure`). |
| `Papers/arxiv_2410_14163/HyperbolaGeometry.lean` | Rectangular hyperbola $G = \{(x, y) \in \mathbb{R}^2 \mid (x - u)(y - v) = w\}$ (`hyperbolaSet`), degenerate two-line decomposition (`hyperbolaSet_zero_eq`), connected-component branch decomposition, convexity/concavity, and strict monotonicity for $w > 0$ (`hyperbolaSet_pos_geometry`) and $w < 0$ (`hyperbolaSet_neg_geometry`), and single-branch unit-square intersection (`hyperbolaSet_unitSquare_single_branch`). |
| `Papers/arxiv_2410_14163/TwoVarAggregation.lean` | Two-variable exact aggregation theorem (`exists_finite_aggClosure_eq_convexHull_one_one`, Section 2 Theorem 1 and Section 5): for $n_1 = n_2 = 1$, there exists a finite set $T \subseteq \mathbb{R}^2$ with $|T| \le 3$ whose aggregation closure equals $\mathrm{conv}(S)$. |
| `Papers/arxiv_2410_14163/TwoVarExample.lean` | Worked two-variable singleton example (Section 2 Example 1): feasible set and convex hull equal $\{(1/2, 1/2)\}$, the two individual constraint convex hulls strictly overestimate $\mathrm{conv}(S)$ (`exOne_two_agg_strict_superset`), and adding $\lambda = (1, -1)$ recovers $\mathrm{conv}(S)$ (`exOne_three_agg_eq_convexHull`). |
| `Papers/arxiv_2410_14163/InfiniteAggregation.lean` | Concrete $(1, 2)$ witness $x y_1 = 1/2, x y_2 = 1/2$ (Section 6 Observation 2, Claims 1–3, explicit convex hull, finite-aggregation strict inclusion, and full-closure equality) and lifted existence theorem (`exists_infinite_aggClosure_needed`, Section 2 Theorem 2) for all $n_1, n_2 \ge 1$ with $n_1 + n_2 \ge 3$. |
| `Papers/arxiv_2410_14163/AggregationFailure.lean` | Concrete $(1, 2)$ aggregation-failure witness (Section 7 separating hyperplane and six-case convex combination proof that $(7/10, 7/8, 1/6) \in \bigcap_{\lambda \in \mathbb{R}^2} \mathrm{conv}(S_\lambda) \setminus \mathrm{conv}(S)$) and lifted existence theorem (`exists_aggClosure_strict_superset`, Section 2 Theorem 3) for all $n_1, n_2 \ge 1$ with $n_1 + n_2 \ge 3$. |
| `Papers/arxiv_2410_14163.lean` | Root umbrella module re-exporting all modules under `namespace Papers.arxiv_2410_14163`. |
