# Exact Verification of First-Order Methods via Mixed-Integer Linear Programming (`arXiv:2412.11330v7`)

Lean 4 formalization of the mathematical formulations, polyhedral convex hull characterizations, bound-tightening methods, and first-order optimization examples from *Exact Verification of First-Order Methods via Mixed-Integer Linear Programming* (`arXiv:2412.11330v7`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three minor mathematical discrepancies identified in an earlier preprint draft during formalization, together with formal counterexamples and amended formulations. All three repairs are already incorporated into the pinned `arXiv:2412.11330v7` source (`main_errataed.tex`, included by `main.tex`).

### 1. Objective $\ell_\infty$-Norm Big-$M$ Upper Bound (`subsec:obj`, `eq:obj_reformulation`, Section 2.1)

- **Earlier preprint statement**: For $t = s^K - s^{K-1} \in [\underline{t}, \overline{t}]$, the MILP formulation of $\delta_K = \|t\|_\infty$ wrote
  $$t^+ + t^- \le \delta_K \le t^+ + t^- + \max\{\overline{t}, -\underline{t}\} \odot (\mathbf{1} - \gamma), \qquad \mathbf{1}^\top \gamma = 1, \quad \gamma \in \{0, 1\}^d,$$
  using the coordinatewise Big-$M$ vector $\max\{\overline{t}_i, -\underline{t}_i\}$ in each row $i$.
- **Note**: In row $i$, the upper bound must remain valid when $\gamma_i = 0$ and $\gamma_j = 1$ for some $j \ne i$ that attains $\|t\|_\infty$. If $\max\{\overline{t}_i, -\underline{t}_i\} < \|t\|_\infty$, row $i$ enforces $\delta_K \le |t_i| + \max\{\overline{t}_i, -\underline{t}_i\} < \|t\|_\infty \le \delta_K$, rendering the system infeasible.
- **Counterexample and formalization**: On $d = 2$ with $\underline{t} = (-10, -1)$, $\overline{t} = (10, 1)$, and $t = (10, 0)$, the coordinatewise formulation has no feasible binary assignment (`Papers.arxiv_2412_11330.erratum_obj_milp_local_bigM_infeasible`). Replacing the coordinatewise multiplier by the uniform scalar Big-$M$ constant $M_t = \max_{j} \max\{\overline{t}_j, -\underline{t}_j\}$ (`objMilpBigM`)—as now incorporated in `main_errataed.tex` (`eq:obj_reformulation`)—restores exact equivalence $\delta_K = \|t\|_\infty$ (`Papers.arxiv_2412_11330.isObjMilpFeasible_iff_eq_norm`).

### 2. Unconstrained Quadratic Proximal Step Scaling (Section 2.2)

- **Earlier preprint statement**: Specializing the constrained quadratic proximal operator $\mathrm{prox}_{\lambda f(\cdot, x)}(v) = \arg\min_z \{(1/2)z^\top P z + x^\top z + (1/(2\lambda))\|z - v\|_2^2\}$ (`eq:prox_constrained_qp`) by removing the linear constraints $Az = b$, the earlier draft wrote
  $$(P + \lambda^{-1} I) w = v - x.$$
- **Note**: Differentiating $(1/2)z^\top P z + x^\top z + (1/(2\lambda))\|z - v\|_2^2$ with respect to $z$ yields $Pz + x + \lambda^{-1}(z - v) = 0$, so the right-hand side retains the factor $\lambda^{-1}$ on $v$: $(P + \lambda^{-1} I)w = \lambda^{-1} v - x$.
- **Counterexample and formalization**: On $d = 1$ with $P = 0$, $x = 0$, $v = 1$, and $\lambda = 2$, the unscaled equation gives $w = 2 \ne 1 = \mathrm{prox}_{2 f(\cdot, 0)}(1)$ (`Papers.arxiv_2412_11330.erratum_unconstrained_prox_missing_inv_lam`). The repaired system $(P + \lambda^{-1} I) w = \lambda^{-1} v - x$ (now incorporated in `main_errataed.tex`) is proved equivalent to global proximal optimality in `Papers.arxiv_2412_11330.unconstrainedQpProx_iff_minimizer`.

### 3. Degenerate Branch Thresholds in Soft-Thresholding Convex Hull (`thm:softthreshold_convhull`, Section 2.3)

- **Earlier preprint statement**: In the piecewise case split for $\mathrm{conv}(\Phi)$ with $\Phi = \{(y, w) \in [\underline{y}, \overline{y}] \times \mathbb{R} \mid w = \mathcal{T}_\lambda(a^\top y)\}$ ($\lambda > 0$), the first two branches stated $w = a^\top y - \lambda$ for $\ell_J \ge 0$ and $w = a^\top y + \lambda$ for $u_J \le 0$.
- **Note**: On $[\ell_J, u_J]$, the soft-thresholding function $\mathcal{T}_\lambda(t)$ coincides identically with $t - \lambda$ only when $\ell_J \ge \lambda$ (since $\mathcal{T}_\lambda(t) = 0 \ne t - \lambda$ for $t \in [0, \lambda)$), and with $t + \lambda$ only when $u_J \le -\lambda$.
- **Counterexample and formalization**: On $d = 1$ with $a = (1)$, $\underline{y} = (0)$, $\overline{y} = (2)$, and $\lambda = 1$, one has $\ell_J = 0 \ge 0$ and $(y, w) = ((0), 0) \in \Phi \subseteq \mathrm{conv}(\Phi)$, yet $w = 0 \ne a^\top y - \lambda = -1$ (`Papers.arxiv_2412_11330.erratum_softThreshold_case_split_zero_threshold`). The sharp branch thresholds $\ell_J \ge \lambda$ and $u_J \le -\lambda$ (now reflected in `main_errataed.tex`) are proved in `Optimization.mem_convexHull_graphOnBox_softThreshold_iff_of_le_boxMin` and `Optimization.mem_convexHull_graphOnBox_softThreshold_iff_of_boxMax_le_neg`.

## Source & Attribution

- **Title**: *Exact Verification of First-Order Methods via Mixed-Integer Linear Programming*
- **Author(s)**: Vinit Ranjan, Jisun Park, Stefano Gualandi, Andrea Lodi, Bartolomeo Stellato
- **Copyright**: Copyright © 2026 Vinit Ranjan, Jisun Park, Stefano Gualandi, Andrea Lodi, Bartolomeo Stellato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11330v7 (`arXiv:2412.11330v7`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, MILP encodings, polyhedral convex hulls, Big-$M$ exactness theorems, interval/operator-theoretic/OBBT/sequential bound-tightening theorems, and concrete QP/LP algorithm instantiations in Sections 1–4 of `arXiv:2412.11330v7` are formalized under standard Lean axioms. Proposition 2.1's $O(d + p)$ separation time-complexity bound is outside the scope of the Lean formalization, although its underlying sorted-threshold mathematical characterizations and separation equivalences are formalized. Empirical solver runtimes, Gurobi/MOSEK benchmark comparisons, and numerical plots in Section 4 and Appendices A–B are computational experiments outside the scope of formal proof. Three minor formula discrepancies identified in an earlier preprint draft (and already patched in `main_errataed.tex`) are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2412_11330`)

- [`Papers/arxiv_2412_11330.lean`](Papers/arxiv_2412_11330/): top-level module re-exporting all formalization components.
- [`Papers/arxiv_2412_11330/Formulation.lean`](Papers/arxiv_2412_11330/Formulation.lean): parametric conic quadratic programs (`eq:prob`), the worst-case fixed-point residual verification problem (`eq:verify`, `eq:vp`), multi-step iteration decompositions (`eq:iterations`), the $\ell_\infty$-norm objective MILP encoding (`subsec:obj`, `eq:obj_reformulation`), and explicit/implicit affine step encodings (`eq:affinestep`, `eq:gd_step`, `eq:prox_constrained_qp`).
- [`Papers/arxiv_2412_11330/Bounds.lean`](Papers/arxiv_2412_11330/Bounds.lean): interval bound propagation (`subsec:bound_tightening`), fixed-point residual propagation (`prop:fp_bound_prop`), contractive and averaged operator residual bounds, the $\ell_1$ initial-radius MILP upper bound (`prob:initrad_milp`), combined preprocessing bounds (`eq:tightest_preprocess_bound`), optimization-based bound tightening (`prob:optboundtightLP`), sequential post-processing across iterations (`prop:bound_postprocess`), and warm-start trajectory extensions.
- [`Papers/arxiv_2412_11330/Examples.lean`](Papers/arxiv_2412_11330/Examples.lean): sparse coding Lasso QP reformulation (`ex:vanillamilp`, `prob:lasso`, `eq:lasso_qpprob`), ISTA (`eq:istastep`), FISTA (`eq:fista_iter`), orthant and box projected gradient descent, minimum-cost network flow LP (`prob:mincostflow`), standard and momentum PDHG (`eq:pdhg_vanilla`, `eq:pdhg_momentum`), and sample-maximum lower bounds.
- [`Papers/arxiv_2412_11330/PiecewiseSteps.lean`](Papers/arxiv_2412_11330/PiecewiseSteps.lean): end-to-end integration of piecewise-affine steps (`eq:pwa_steps`, `thm:softthreshold_convhull`, `prop:separation_procedure`, `thm:relu_convhull`, `thm:satlin_convhull`), concrete `ParametricQP` instantiations for Lasso and network flow, and OBBT verification on piecewise-affine algorithms.

### Reusable Polyhedral Theory (`PaperLib.Optimization.PiecewiseLinear.*`)

- `PaperLib/Optimization/PiecewiseLinear/BoxActivation.lean`: axis-aligned boxes, sign-oriented extremal corners, subset linear bounds, normalized coordinates, universal two-point box convex splittings, and piecewise-affine scalar activations (`relu`, `softThreshold`, `satLin`).
- `PaperLib/Optimization/PiecewiseLinear/ReLUBounds.lean`: exact polyhedral convex hull, single-cut sorted-prefix separation, and binary Big-$M$ exactness for shifted ReLU (`thm:relu_convhull`).
- `PaperLib/Optimization/PiecewiseLinear/SoftThresholdHull.lean`: exact polyhedral convex hull, degenerate-box single-branch characterizations, sign-splitting, sorted-prefix/suffix separation, and binary Big-$M$ exactness for soft-thresholding (`thm:softthreshold_convhull`, `prop:separation_procedure`).
- `PaperLib/Optimization/PiecewiseLinear/SatLinHull.lean`: exact polyhedral convex hull, degenerate-box single-branch characterizations, sorted-prefix/suffix separation, and binary Big-$M$ exactness for the saturated linear unit (`thm:satlin_convhull`).
