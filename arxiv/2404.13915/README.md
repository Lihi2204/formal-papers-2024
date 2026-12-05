# Angle-Aware Coverage with Camera Rotational Motion Control (`arXiv:2404.13915v1`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical formulations, control barrier functions, quadratic programming controller reformulation, and Boolean coverage analysis in Zhiyuan Lu, Muhammad Hanif, Takumi Shimizu, and Takeshi Hatanaka, *Angle-Aware Coverage with Camera Rotational Motion Control* (`arXiv:2404.13915v1`).

## Formalization Notes

The notes below record formalization notes and statement discrepancies identified in Zhiyuan Lu, Muhammad Hanif, Takumi Shimizu, and Takeshi Hatanaka, *Angle-Aware Coverage with Camera Rotational Motion Control* (`arXiv:2404.13915v1`, `main.tex`). Each item is paired with a compiling witness in the Lean formalization under standard Lean axioms.

### 1. Regularity Locus for Differentiability of the Performance Function (Section 2.2, Equations (4)–(6))

- **Compiled location**: `main.tex`, Section 2.2, lines 251–255; Theorem 3.1, lines 334–335.
- **Note**: Section 2.2 states that the Gaussian-composed performance function $h(p_i, q_j)$ has a continuous nonzero gradient with respect to $p_i$, and Theorem 3.1 differentiates $I_i$ with respect to $p_i$ assuming only that no $q_j$ lies on the boundary of $\mathcal{V}_i(p)$. However, $h_1$ and $h_2$ compose squares with $\arccos$ of normalized inner products, so:
  1. Whenever $h(p_i, q_j) = 1$, $p_i$ is a global maximizer of $h(\cdot, q_j) \le 1$, so its Fréchet derivative and Riesz gradient vanish (`gradient_coveragePerf_eq_zero_of_eq_one` in `Geometry.lean`).
  2. Along exact optical-axis alignment $\eta_i = \Vert v_{ij}\Vert^{-1} v_{ij}$ (where $\eta_i \cdot v_{ij} / \Vert v_{ij}\Vert = 1$) with $\mathrm{fov} \ne 0$ and $\sigma_1 \ne 0$ — including the initial downward camera pose $\varphi_i = 0, \phi_i = \pi/2$ directly above a target cell in Section 5 — $\arccos(\cos s) = |s|$ produces a conical kink where $h(\cdot, q_j)$ is continuous but not Fréchet differentiable.
- **Formalization**: Differentiability is proved on the open regular locus `IsRegularObservation` ($v_{ij}^w \ne 0$ and both normalized inner products strictly in $(-1, 1)$; `differentiableAt_coveragePerf` in `Geometry.lean`), with a concrete benchmark witness for conical non-differentiability (`not_differentiableAt_coveragePerf_of_collinear` and `exists_collinear_not_differentiableAt_coveragePerf` in `Geometry.lean`).

### 2. Orientation of the Voronoi-Like Partition Inequality (Section 3, Equation (11))

- **Compiled location**: `main.tex`, Section 3, equation (11), line 293.
- **Note**: Equation (11) defines
  $$\mathcal{V}_i(p) := \{j \in \mathcal{M} \mid h(p_i, q_j) \le h(p_k, q_j)\ \forall k \in \mathcal{I}\},$$
  which assigns each target $q_j$ to drones *minimizing* $h(\cdot, q_j)$ rather than *maximizing* it. Under this $\le$ orientation, neither equation (9) ($-\sum_i I_i = -\sum_j \delta \max_i h(p_i, q_j) \psi_j$) nor the Appendix A equation (19) substitution $\dot{\psi}_j = -\delta h(p_i, q_j) \psi_j$ on $j \in \mathcal{V}_i(p)$ holds.
- **Formalization**: Both the printed sublevel cell `printedVoronoiCell` and the dominance cell `voronoiCell` ($\forall k,\ h(p_k, q_j) \le h(p_i, q_j)$) are formalized in `ImportanceObjective.lean`. Theorem `exists_printedVoronoiCell_sum_ne_objective_rate` exhibits a three-drone benchmark configuration where `NoVoronoiBoundary` holds yet `printedVoronoiCell` violates both equation (9) and the equation (19) substitution, while `neg_sum_droneContribution_eq_of_noVoronoiBoundary` and `hasDerivAt_importance_of_mem_voronoiCell` prove both identities for `voronoiCell`.

### 3. Algebraic Factors and Signs in the QP Reformulation (Section 3, Theorem 3.1, Equations (17)–(18) & Appendix A, Equations (19)–(22))

- **Compiled location**: `main.tex`, Section 3, Theorem 3.1, equations (17a)–(18a), lines 349–361; Appendix A, equations (19)–(21), lines 547–561.
- **Note**:
  1. Equation (17a) prints $\xi_{1i} := \sum_{j \in \mathcal{V}_i(p)} \delta \frac{\partial h(p_i, q_j)}{\partial p_i} h(p_i, q_j) \psi_j$, introducing an extraneous factor of $h(p_i, q_j)$ compared to the derivative of $I_i = \sum_{j \in \mathcal{V}_i(p)} \delta h(p_i, q_j) \psi_j$ in Appendix A equation (19).
  2. Equation (18a) and Appendix A equation (20) print $+2(\phi_i - (\phi_{\min} + \phi_{\max})/2)$ in the fourth component instead of $-2(\phi_i - (\phi_{\min} + \phi_{\max})/2)$ for $\frac{\partial b_{i,\phi}}{\partial \phi_i}$, reversing the sign of $\dot{b}_{i,\phi}$.
  3. Equation (17b) prints $a\,\delta h(p_i, q_j)$ instead of $a_1\,\delta h(p_i, q_j)$ (written with $a_1$ in Appendix A equation (21)), and Appendix A equations (19)–(20) omit the velocity input $u_i$ in the gradient inner products.
- **Formalization**: `QPController.lean` formalizes the exact barrier gradients `rateBarrierGrad` and `gimbalVertBarrierGrad`, proves the derivative identities `hasDerivAt_rateBarrier` and `hasDerivAt_gimbalVertBarrier`, proves the QP equivalence `th_qp_form_equiv`, and provides concrete counterexamples `exists_printed_xi1_ne_rateBarrierGrad` and `exists_printed_chi1_ne_gimbalVertBarrierGrad` showing that the printed formulas disagree with the true derivatives.

### 4. Target-to-Drone Ray Orientation in the Section 5 Boolean Coverage Metric (Section 2.1, Equations (2)–(3) & Section 5)

- **Compiled location**: `main.tex`, Section 2.1, equations (2)–(3), lines 187–200; Section 5, lines 459 and 504–511.
- **Note**: Under equations (2)–(3), $v_{ij}^w = [x_j - x_i, y_j - y_i, z_j - z_c]^\top$ points from the drone at altitude $z_c = 1$ down to the target at $z_j \in [0, 0.5]$ (so its vertical component $z_j - z_c < 0$ is negative), whereas the desired viewing direction $v_j = [\cos\theta_j^h \cos\theta_j^v, \sin\theta_j^h \cos\theta_j^v, \sin\theta_j^v]^\top$ for $\theta_j^v \in [\pi/6, \pi/2]$ has positive vertical component $\sin\theta_j^v \ge 1/2$. Consequently, the angle between $v_j$ and $+v_{ij}^w$ always exceeds $\pi/2 - \theta_j^v$, so no drone state can satisfy $\arccos(v_j \cdot v_{ij}^w / \Vert v_{ij}^w\Vert) \le \pi/16$ on Section 5's domain (`not_isPointCoveredBy_of_targetZ_lt` in `BooleanCoverage.lean`). Measuring the line from the target to the drone via $-v_{ij}^w / \Vert v_{ij}^w\Vert$ restores non-trivial coverage.
- **Formalization**: Both conventions are formalized (`IsPointCoveredBy` using $+v_{ij}^w$ and `IsPointCoveredFromAbove` using $-v_{ij}^w$ in `BooleanCoverage.lean`), and fixed-downward camera impossibility holds under both (`not_isPointCoveredBy_fixedDownwardState` and `not_isPointCoveredFromAbove_fixedDownwardState`).

## Source & Attribution

- **Title**: *Angle-Aware Coverage with Camera Rotational Motion Control*
- **Author(s)**: Zhiyuan Lu, Muhammad Hanif, Takumi Shimizu, Takeshi Hatanaka
- **Copyright**: Copyright © 2024 Zhiyuan Lu, Muhammad Hanif, Takumi Shimizu, Takeshi Hatanaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.13915 (`arXiv:2404.13915v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all mathematical definitions, differential laws, Voronoi dominance decompositions, Theorem 3.1, Remark 2 feasibility, closed-loop barrier invariance, and Section 5 Boolean point-coverage metrics from `arXiv:2404.13915v1` (`main.tex`). Empirical CPU/GPU runtime benchmarks (Section 4, Table 1, Fig. 5) and numerical ROS simulation trajectories (Section 5, Figs. 6–8) are outside the mathematical theorem scope.
- **Statement clarifications**: Where equations in `arXiv:2404.13915v1` contain sign or algebraic typos (such as the inequality direction in equation (11), the extra factor in equation (17a), the sign in equations (18a) and (20), and the vector orientation in equation (5)), both the literal printed expressions and the mathematically corrected definitions are formalized with explicit counterexamples documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2404_13915.lean`](Papers/arxiv_2404_13915/): Root umbrella importing all formalization modules.
- [`Papers/arxiv_2404_13915/Geometry.lean`](Papers/arxiv_2404_13915/Geometry.lean): 4D drone-gimbal state space $\mathcal{P} \times [0, 2\pi) \times [0, \pi/2]$, single-integrator kinematics $\dot{p}_i = u_i$ (equation (1)), 5D virtual target space $\mathcal{Q}_c$, $\mathrm{SO}(3)$ camera frames, relative position vectors $v_{ij}, v_{ij}^w$ (equation (2)) and viewing direction $v_j$ (equation (3)), angular penalties $h_1, h_2$ (equations (4)–(5)), Gaussian performance function $h$ (equation (6)), smoothness on the open regular observation locus `IsRegularObservation`, and non-differentiability along optical-axis alignment (`not_differentiableAt_coveragePerf_of_collinear`).
- [`Papers/arxiv_2404_13915/ImportanceObjective.lean`](Papers/arxiv_2404_13915/ImportanceObjective.lean): Team maximum coverage performance `maxDronePerf`, importance-index ODE $\dot{\psi}_j = -\delta \max_i h(p_i, q_j) \psi_j$ (equation (7)), exact exponential-integral solution, global objective $J = \sum_j \psi_j$ (equation (8)), asymptotic convergence $J(t) \to 0$, finite-horizon task-completion bound $T \le J(0)/\gamma$, Voronoi-like dominance cells $\mathcal{V}_i(p)$ and contributions $I_i$ (equations (9)–(11)), tie-broken partition on `Fin n`, and counterexample to the printed $\le$ orientation in equation (11) (`exists_printedVoronoiCell_sum_ne_objective_rate`).
- [`Papers/arxiv_2404_13915/QPController.lean`](Papers/arxiv_2404_13915/QPController.lean): Local and global extended class $\mathcal{K}$ functions, control barrier candidates $b_{i,I} = I_i - \gamma/n$ (equation (12)) and $b_{i,\phi}$ (equations (13)–(14)), CBF-based QP (equation (15)) and affine-constrained QP reformulation (equations (16)–(18), Theorem 3.1, Appendix A), Remark 2 slack-variable feasibility, existence and uniqueness of the QP minimizer, forward invariance of $b_{i,\phi} \ge 0$, task-rate preservation $\dot{J} \le -\gamma$, and counterexamples to the printed algebraic typos in equations (17a), (18a), and (20).
- [`Papers/arxiv_2404_13915/BooleanCoverage.lean`](Papers/arxiv_2404_13915/BooleanCoverage.lean): Section 5 Boolean point-coverage predicates (`IsPointCoveredBy` and `IsPointCoveredFromAbove`), lower bound on `coveragePerf`, burst-sampled cumulative uncovered-point counts, spherical triangle inequality, impossibility of covering shallow-elevation targets ($\theta_j^v = \pi/6$) with a fixed downward camera at $\mathrm{fov} = \pi/6$ and $\tau = \pi/16$, and strict uncovered-count separation achieved by gimbal rotational control.
