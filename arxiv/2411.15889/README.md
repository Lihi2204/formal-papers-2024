# Extensions of the Successive Approximation Method for Hierarchical Optimal Control and Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Getachew K. Befekadu, *"Further extensions on the successive approximation method for hierarchical optimal control problems and its application to learning"*, `arXiv:2411.15889v1` (`math.OC`, 2024).

## Formalization Notes

The notes below record five mathematical statement discrepancies encountered while formalizing Getachew K. Befekadu, *"Further extensions on the successive approximation method for hierarchical optimal control problems and its application to learning"*, `arXiv:2411.15889v1`, in Lean 4 (`namespace Papers.arxiv_2411_15889`). For each item, the codebase includes a concrete counterexample satisfying the paper's standing assumptions alongside a amended theorem capturing the intended mathematical mechanism.

---

### 1. Follower Extremum Condition on Compact Control Sets

- **Source location (`arXiv:2411.15889v1`)**: Section 2, *Optimality statement for the follower*, item `(iii)`, Equation `(2.11)` (`.tex` lines 202–205), under General Assumption `(iv)(a)` (Section 2, `.tex` line 160: $U \subset \mathbb{R}^p$ compact).
- **Note**: Equation `(2.11)` writes the unconstrained interior stationarity condition $\partial H_2(\theta^{u_2}, p_2, u_2) / \partial u_2 = 0$ on $[0, T]$ for every optimal admissible follower control $u_2 \in \mathcal{U}_2$. Because $U \subset \mathbb{R}^p$ is compact, an optimal follower control can attain its minimum on the boundary $\partial U$, where Pontryagin's minimum principle yields a normal-cone variational inequality rather than a vanishing control gradient.
- **Counterexample (`FollowerOptimality.lean`)**: `Papers.arxiv_2411_15889.errata_follower_extremum_boundary_counterexample` constructs a one-dimensional instance (`p = 1`, $T = 1$, $\alpha = \beta = 1$, $\Omega_1 = \varnothing$, $\Omega_2 = [0, 1]$, zero empirical risk $J_0 = 0$ from a zero-residual squared-error dataset, initial state $\theta_0 = e_0$, and compact convex control set $U = \overline{B}(e_0 / 2, 1 / 2) = [0, 1] e_0$) satisfying all standing assumptions `(iv)(a)`–`(c)`. The boundary control $u_2 \equiv 0 \in \partial U$ globally minimizes $J_2$, yet $\nabla_{u_2} H_2(\theta(t), p_2(t), u_2(t)) = (1 - t) e_0 \neq 0$ for every $t \in [0, 1)$.
- **Amended statements (`FollowerOptimality.lean`)**:
  - `Papers.arxiv_2411_15889.follower_pontryagin_variational_inequality` proves the constrained variational inequality $\int_0^T \langle \nabla_{u_2} H_2(t), v(t) - u_2(t) \rangle \, dt \ge 0$ for all admissible $v$ taking values in a convex control set $U$.
  - `Papers.arxiv_2411_15889.follower_interior_euler_lagrange` recovers almost-everywhere vanishing of $\nabla_{u_2} H_2$ on $[0, T]$ whenever $u_2([0, T])$ lies at uniform positive distance inside the interior of $U$.

---

### 2. Uniqueness of the Follower Response Mapping Without Convexity of $J_0$

- **Source location (`arXiv:2411.15889v1`)**: Section 2, Remark 1, Equation `(2.13)` (`.tex` lines 213–218).
- **Note**: Remark 1 states that the follower Euler–Lagrange critical-point system `(2.9)`–`(2.11)` induces a unique response mapping $u_2 = \mathcal{F}[u_1 \chi_{\mathcal{U}_1}]$ for nonlinear learning models satisfying the standing assumptions `(iv)(a)`–`(c)`. Note that `(iv)(b)` requires convexity of the shifted velocity set $\{- \nabla J_0(\theta, \mathcal{Z}^{(1)}) + u \mid u \in U\}$ for each fixed $\theta$ (which is equivalent to convexity of $U$), without imposing convexity of the empirical risk $\theta \mapsto J_0(\theta, \mathcal{Z}^{(1)})$. For smooth nonconvex empirical risks $J_0$, the follower state-adjoint-stationarity system can admit multiple distinct interior solutions.
- **Counterexample (`BestResponse.lean`)**: `Papers.arxiv_2411_15889.errata_remark1_follower_nonunique_counterexample` constructs a $C^\infty$ globally Lipschitz-gradient empirical risk $J_0 : \mathbb{R}^2 \to \mathbb{R}$ on $T = 1$, $\alpha = \beta = 1$, $\Omega_1 = \varnothing$, $\Omega_2 = [0, 1]$, compact ball $U = \overline{B}(0, 3)$, and initial state $\theta_0 = (2\sqrt{2}, 0)$ satisfying all standing assumptions `(iv)(a)`–`(c)`, together with two smooth admissible follower controls $u_2^+, u_2^-$ staying uniformly inside the interior $B(0, 5 / 2) \subset U$ that both satisfy the exact forward state equation `(2.9)`, backward adjoint equation `(2.10)`, and pointwise stationarity `(2.11)` everywhere on $[0, 1]$, while differing everywhere on $[0, 1 / 2)$ (and hence on a set of positive Lebesgue measure).
- **Amended statement (`BestResponse.lean`)**: `Papers.arxiv_2411_15889.existsUnique_followerBestResponse_linearSq` proves global existence and almost-everywhere uniqueness on $[0, T] \cap \Omega_2$ of the optimal follower response for the convex linear-regression squared-error empirical risk $J_0(\theta) = \frac{1}{m_1} \sum_{i=1}^{m_1} \frac{1}{2}(\langle \theta, x_i \rangle - y_i)^2$ over any nonempty compact convex control set $U$.

---

### 3. Leader Terminal Costate Normalization, Dataset Index, and Follower Sensitivity

- **Source location (`arXiv:2411.15889v1`)**: Section 2, *Optimality statement for the leader*, Equations `(2.14)`–`(2.20)` (`.tex` lines 220–246).
- **Note**: Equation `(2.15)` imposes the equality terminal constraint $\Phi(\theta^{u_1}(T), \mathcal{Z}^{(2)}) = z$ on the validation dataset $\mathcal{Z}^{(2)}$, whereas the backward terminal condition in `(2.18)` fixes $p_1(T) = - \partial \Phi(\theta, \mathcal{Z}^{(1)}) / \partial \theta \vert_{\theta = \theta^{u_1}(T)}$ (referencing $\mathcal{Z}^{(1)}$ and fixing the terminal multiplier to $-1$ rather than an undetermined Lagrange multiplier $\nu$), and `(2.19)` omits the adjoint sensitivity $D\mathcal{F}[u_1]^*$ of the coupled follower response mapping $\mathcal{F}$ when differentiating `(2.16)` with respect to $u_1$. Even when the follower domain is empty ($\Omega_2 = \varnothing$) and $\mathcal{Z}^{(2)}$ is used consistently in $p_1(T)$, fixing the multiplier to $-1$ conflicts with interior stationarity `(2.19)` at a constrained global minimizer.
- **Counterexample (`LeaderOptimality.lean`)**: `Papers.arxiv_2411_15889.errata_leader_transversality_counterexample` constructs a one-dimensional linear least-squares instance (`p = 1`, $T = 1$, $\Omega_1 = [0, 1]$, $\Omega_2 = \varnothing$, $U = \overline{B}(0, 2)$, $\theta_0 = 0$) in which the interior control $u_1 \equiv e_0$ maintains $\theta \equiv 0$, satisfies the regular terminal constraint $\Phi(\theta(1), \mathcal{Z}^{(2)}) = 1 / 2$ (with surjective linearized terminal map), and globally minimizes $J_1 \ge 0$ with $J_1[u_1] = 0$, while both fixed terminal conditions $p_1(1) = -\nabla J_0(\theta(1))$ and $p_1(1) = -\nabla \Phi(\theta(1))$ yield $\nabla_{u_1} H_1(t) \neq 0$ for every $t \in [0, 1]$.
- **Amended statements (`LeaderOptimality.lean`)**:
  - `Papers.arxiv_2411_15889.leader_lagrange_multiplier_optimality` applies Banach-space Lagrange multipliers on $L^2([0, T])$ to establish nontrivial Fritz John multipliers $(\lambda_0, \nu) \neq (0, 0)$ with terminal costate $p_1(T) = \nu \nabla \Phi(\theta(T))$ (normalizable to $\lambda_0 = 1$ under linearized terminal regularity) together with the coupled sensitivity term $(D\mathcal{F})^*(p_1 \chi_{\Omega_2})$.
  - `Papers.arxiv_2411_15889.leader_lagrange_multiplier_gauss_seidel` specializes this optimality condition to fixed follower controls (matching the Gauss–Seidel step in `ALGORITHM - O` Step 5 and `ALGORITHM - 1` Step 4), yielding $\nabla_{u_1} H_1 = 0$ almost everywhere on $[0, T]$ for interior optimal controls with $p_1(T) = \nu \nabla \Phi(\theta(T))$.

---

### 4. Follower Intermediate-State Cost and Subinterval Gradient Identities

- **Source location (`arXiv:2411.15889v1`)**: Section 3.2.1, *Intermediate state variable w.r.t. the follower*, Equations `(3.7)`–`(3.9)` and the unnumbered display on `.tex` line 350 (`.tex` lines 326–351).
- **Note**: Defining the intermediate state at grid nodes by the state-costate convex combination $m_2^{u_2}(t_k) = \frac{T - t_k}{T} \theta^{u_2}(t_k) + \frac{t_k}{T} p_2(t_k)$ in `(3.7)` while restarting each subinterval trajectory from $\theta(t_k) = m_2^{u_2}(t_k)$ and penalizing $\frac{1}{2}\Vert m_2^{u_2}(t_{k+1}) - \theta(t_{k+1}) \Vert^2$ introduces nonzero jump defects whenever $m_2^{u_2}(t_k) \neq \theta^{u_2}(t_k)$ (for instance at $t_N = T$, where $p_2(T) = 0$ forces $m_2^{u_2}(T) = 0$ even when $\theta^{u_2}(T) \neq 0$). Consequently, in general $m_2^{u_2}$ does not minimize $\bar{J}_2[u_2 \mid m]$ in `(3.9)`, $\bar{J}_2[u_2 \mid m_2^{u_2}] \neq J_2[u_2]$, and the directional derivative of $(T / \delta) J_2^k$ does not match the global directional derivative of $J_2[u_2]$ restricted to $[t_k, t_{k+1}]$.
- **Counterexample (`IntermediateState.lean`)**: `Papers.arxiv_2411_15889.errata_intermediateState_follower_counterexample` evaluates a one-dimensional instance (`p = 1`, $T = 1$, $N = 2$, $\alpha = \beta = 1$, $J_0 = 0$, $U = \overline{B}(0, 1)$, $\theta_0 = e_0$, $u_1 = u_2 = 0$) satisfying all standing assumptions, showing simultaneously that $J_2[0] = 1 / 2$ whereas $\bar{J}_2[0 \mid m_2^0] = 65 / 64 \neq 1 / 2$, an alternative interior node $m_{\mathrm{alt}}(t_1) = \frac{4}{9} e_0$ achieves strictly smaller cost $\bar{J}_2[0 \mid m_{\mathrm{alt}}] = 29 / 36 < 65 / 64$ (disproving `(3.9)`), and along a variation $\eta$ supported on $[1 / 2, 1]$ the global directional derivative is $1 / 8$ while $(T / \delta) \frac{d}{d\varepsilon} J_2^1[\varepsilon \eta \mid m_2^0]\vert_{\varepsilon=0} = 27 / 32 \neq 1 / 8$.
- **Amended statements (`MultipleShooting.lean`)**:
  - `Papers.arxiv_2411_15889.totalDecomposedFollowerCost_eq_followerReducedCost` proves that matching shooting nodes to the continuous trajectory ($m_k = \theta(t_k)$ for $0 \le k \le N$) yields the exact identity $\bar{J}_2[u_2 \mid m] = J_2[u_2]$, and `Papers.arxiv_2411_15889.totalDecomposedFollowerCost_min_of_gradient_zero` establishes global minimization at an uncontrolled critical point.
  - `Papers.arxiv_2411_15889.hasDerivAt_subintervalFollowerCost_adjointTarget` proves that starting subinterval $k$ at $\theta(t_k)$ and setting the right-endpoint target to the shifted adjoint state `adjointShootingTarget` ($\theta(t_{k+1}) - \frac{\delta}{T} p_2(t_{k+1})$) makes the scaled subinterval directional derivative $(T / \delta) \frac{d}{d\varepsilon} J_2^k[u_2 + \varepsilon \eta]\vert_{\varepsilon=0}$ match the exact Pontryagin global directional derivative $\int_{t_k}^{t_{k+1}} \langle p_2(t) + \beta u_2(t) \chi_{\Omega_2}(t), \eta(t) \chi_{\Omega_2}(t) \rangle \, dt$.

---

### 5. Feasibility of the Leader Interior Subinterval Endpoint Constraint

- **Source location (`arXiv:2411.15889v1`)**: Section 3.2.2, *Intermediate state variable w.r.t. the leader*, Equation `(3.10)` and the unnumbered subproblem constraint on `.tex` line 377 (`.tex` lines 369–380).
- **Note**: The subinterval leader subproblem on $[t_k, t_{k+1}]$ imposes the equality constraint $m_1^{u_1}(t_{k+1}) = -\partial \Phi(\theta, \mathcal{Z}^{(1)}) / \partial \theta \vert_{\theta = \theta^{u_1}(t_{k+1})}$ for every $k \in \{0, \ldots, N - 1\}$. While at the final time $t_N = T$ the definition `(3.10)` reduces to $m_1^{u_1}(T) = p_1(T)$, at interior grid nodes $k < N - 1$ the convex combination $m_1^{u_1}(t_{k+1})$ blends the forward state and backward costate rather than equaling $-\nabla \Phi(\theta(t_{k+1}))$, which can make the subinterval constraint infeasible for every admissible control.
- **Counterexample (`IntermediateState.lean`)**: `Papers.arxiv_2411_15889.errata_leader_subinterval_constraint_infeasible` constructs a one-dimensional instance (`p = 1`, $T = 1$, $N = 2$, $J_0 = 0$, compact convex $U = \overline{B}(0, 1 / 4)$, $\theta_0 = 2 e_0$, $\Phi(\theta) = \theta_0$) satisfying all standing assumptions such that for *every* admissible control $u_1 \in L^\infty([0, 1], U)$ and its exact forward trajectory $\theta$ and backward costate $p_1$, the interior node $t_1 = 1 / 2$ satisfies $m_1^{u_1}(1 / 2) \neq -\nabla \Phi(\theta(1 / 2))$.
- **Amended statement (`MultipleShooting.lean`)**: `Papers.arxiv_2411_15889.sum_subintervalLeaderCost_eq_leaderReducedCost` proves that under multiple-shooting node continuity ($m_k = \theta(t_k)$) without artificial interior transversality constraints, the rescaled sum $(T / \delta) \sum_{k=0}^{N-1} J_1^k$ reproduces the exact global leader reduced cost $J_1$.

## Source & Attribution

- **Title**: *Further extensions on the successive approximation method for hierarchical optimal control problems and its application to learning*
- **Author(s)**: Getachew K. Befekadu
- **Copyright**: Copyright © 2024 Getachew K. Befekadu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.15889 (`arXiv:2411.15889v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, optimality statement, remark, and algorithmic construction in `arXiv:2411.15889v1` (Sections 1–3 and the Appendix) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or open-conjecture hypotheses:

- **Carriers and analytical setting**: finite-dimensional parameter spaces `EuclideanSpace ℝ (Fin p)`, measurable essentially bounded admissible control spaces `IsAdmissibleControl` ($L^\infty([0, T], U)$), Hilbert variation spaces `Lp (EuclideanSpace ℝ (Fin p)) 2 (volume.restrict (Icc 0 T))`, and Carathéodory controlled-gradient and backward-adjoint differential equations on $[0, T]$.
- **Empirical risk, reachability, and Stackelberg formulation (Section 2)**: bootstrap dataset indexing, empirical risk $J_0$ with Fréchet/Riemannian gradients and linear least-squares specialization, shifted velocity sets, Carathéodory trajectories, Grönwall stability and boundedness of reachable sets, measurable Stackelberg control partitions, hierarchical costs $J_1, J_2$, Pontryagin Hamiltonians $H_2, H_1$ with exact partial gradients, and a non-degenerate two-dimensional (`p = 2`, `m₁ = 2`) standing-assumption witness.
- **Pontryagin optimality and follower response (Section 2)**: strict $L^2([0, T])$ Fréchet differentiability of the nonlinear control-to-state trajectory operator, Pontryagin adjoint-linearized duality identities, the constrained follower variational inequality and interior Euler–Lagrange system, global existence and almost-everywhere uniqueness of the follower best response in the linear least-squares setting, and Banach-space Lagrange-multiplier optimality theorems for both Stackelberg-coupled and fixed-follower Gauss–Seidel leader subproblems.
- **Modified successive approximation via augmented Hamiltonians (Section 3.1 & Appendix)**: augmented Hamiltonians $\tilde{H}_2$ and $\tilde{H}_1$, reduction to $H_2, H_1$ at $\gamma_1 = \gamma_2 = 0$ (Remark 2), quadratic completion of squares along nominal trajectories, strong-convexity regularization of the singular leader subproblem, Euclidean metric projection onto nonempty closed convex control sets, fixed-point equivalence with Pontryagin variational inequalities, update operators for `ALGORITHM - O` and `ALGORITHM - 1`, and an $L^2([0, 1])$ contraction theorem at $\gamma_2 = 3 / 4$ on a linear-quadratic problem whose unaugmented sweep ($\gamma_2 = 0$) diverges exponentially.
- **Intermediate state and multiple-shooting methods (Section 3.2)**: uniform time grids $t_k = k \delta$, convex-combination intermediate states $m_2^{u_2}(t_k)$ and $m_1^{u_1}(t_k)$, scaled subinterval functionals $J_2^k$, $\bar{J}_2$, and $J_1^k$, piecewise control concatenation (`ALGORITHM - 2`), average subinterval gradient-norm bounds and convergence (Remark 3), trajectory semigroup restriction, and repaired multiple-shooting cost and shifted-target directional-derivative decompositions.
- **Statement discrepancies and repairs**: five statement discrepancies in `arXiv:2411.15889v1` are paired with concrete counterexamples satisfying the standing assumptions and sharp amended theorems; see `## Formalization Notes`. (Section 1 notes that numerical simulation studies are deferred to separate work, so the source preprint contains no empirical numerical tables or plots.)

## Module Structure

All declarations reside in `namespace Papers.arxiv_2411_15889` and are exported through `Papers/arxiv-2411.15889.lean`:

| Module | Source Coverage (`arXiv:2411.15889v1`) | Principal Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2411.15889/ProblemStatement.lean` | Section 2 (`(i)`–`(iv)`, `(2.1)`–`(2.12)`, `(2.14)`–`(2.20)`) | Empirical risk $J_0$, admissible controls, velocity sets, Carathéodory trajectories, reachable sets, Stackelberg split controls, costs $J_1, J_2$, Hamiltonians $H_2, H_1$ & partial gradients, `p = 2` witness |
| `Papers/arxiv-2411.15889/FollowerOptimality.lean` | Section 2 (`(2.7)`–`(2.12)`, `(2.17)`–`(2.18)`) | Backward adjoints $p_2, p_1$, linearized trajectories, $L^2([0, T])$ Fréchet derivative of state map, Pontryagin variational inequality, interior Euler–Lagrange stationarity, `(2.11)` boundary counterexample |
| `Papers/arxiv-2411.15889/BestResponse.lean` | Section 2 (Remark 1, `(2.13)`) | Global existence and a.e. uniqueness of linear least-squares follower best response; smooth 2D nonconvex counterexample to unconditional response uniqueness |
| `Papers/arxiv-2411.15889/LeaderOptimality.lean` | Section 2 (`(2.14)`–`(2.20)`) | `(2.18)` terminal-costate counterexample, coupled leader Gateaux derivative, Banach-space Lagrange-multiplier optimality & Gauss–Seidel specialization |
| `Papers/arxiv-2411.15889/AugmentedHamiltonian.lean` | Section 3.1 (`(3.1)`–`(3.6)`, Remark 2, `ALGORITHM - 1`) & Appendix (`ALGORITHM - O`) | Augmented Hamiltonians $\tilde{H}_2, \tilde{H}_1$, completion of squares, strong convexity, Euclidean projection minimizers, fixed-point equivalence, $L^2([0, 1])$ contraction vs. unaugmented divergence |
| `Papers/arxiv-2411.15889/IntermediateState.lean` | Section 3.2 (`(3.7)`–`(3.10)`, `ALGORITHM - 2`, Remark 3) | Uniform grid, intermediate states $m_2^{u_2}, m_1^{u_1}$, subinterval functionals $J_2^k, \bar{J}_2, J_1^k$, piecewise control concatenation, average gradient-norm convergence, Section 3.2 counterexamples |
| `Papers/arxiv-2411.15889/MultipleShooting.lean` | Section 3.2 (`(3.7)`–`(3.10)`, `ALGORITHM - 2`) | Semigroup trajectory restriction, repaired follower and leader multiple-shooting cost decompositions, shifted adjoint shooting target & exact subinterval gradient identity |

## Selected Theorems

- **Follower Pontryagin variational inequality**: `follower_pontryagin_variational_inequality` and interior stationarity `follower_interior_euler_lagrange` (`FollowerOptimality.lean`).
- **Follower best-response existence and uniqueness**: `existsUnique_followerBestResponse_linearSq` (`BestResponse.lean`).
- **Leader Lagrange-multiplier optimality**: `leader_lagrange_multiplier_optimality` and `leader_lagrange_multiplier_gauss_seidel` (`LeaderOptimality.lean`).
- **Augmented-Hamiltonian projection and contraction**: `isMinOn_augFollowerHamiltonian_iff_eq_euclideanProj`, `isMinOn_augLeaderHamiltonian_iff_eq_euclideanProj`, `contractingWith_lqAugFollowerSweepL2`, and `augmented_follower_converges_where_unaugmented_diverges` (`AugmentedHamiltonian.lean`).
- **Multiple-shooting cost and gradient decompositions**: `totalDecomposedFollowerCost_eq_followerReducedCost`, `sum_subintervalLeaderCost_eq_leaderReducedCost`, and `hasDerivAt_subintervalFollowerCost_adjointTarget` (`MultipleShooting.lean`).
