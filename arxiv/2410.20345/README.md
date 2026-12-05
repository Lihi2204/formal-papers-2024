# Logarithmically Quantized Distributed Optimization over Dynamic Multi-Agent Networks

Lean 4 formalization of Mohammadreza Doostmohammadian and Sérgio Pequito, *"Logarithmically Quantized Distributed Optimization over Dynamic Multi-Agent Networks"* (`arXiv:2410.20345v1`, LCSS Journal 2024).

## Formalization Notes

All references below are to the compiled LaTeX source `quant_revis3_revised_short2.tex` of Mohammadreza Doostmohammadian and Sérgio Pequito, *"Logarithmically Quantized Distributed Optimization over Dynamic Multi-Agent Networks"* (`arXiv:2410.20345v1`). Every discrepancy listed below is accompanied by a compiling Lean counterexample on canonical carriers satisfying the paper's assumptions and by a amended theorem proved under standard Lean axioms.

---

### 1. Linear Sector Inequality for Logarithmic Quantization

- **Source location**: Section III.A, text following Eq. (5) (line 199), and Section III.B, Eq. (11) and proof of Lemma 1 (lines 239, 245):
  $$\left(1 - \frac{\rho}{2}\right) z \le q(z) \le \left(1 + \frac{\rho}{2}\right) z, \qquad 0 < \rho < 2.$$
- **Note**:
  1. For $z > 0$, the exact ratio $q(z)/z = \exp(\rho [\log(z)/\rho] - \log(z))$ ranges over $[\exp(-\rho/2), \exp(\rho/2)]$. Since $\exp(\rho/2) > 1 + \rho/2$ for every $\rho > 0$, the upper bound $q(z) \le (1 + \rho/2)z$ fails near bin midpoints (for example, at $z = \exp(-\rho/2)$ where $[\log(z)/\rho] = [-1/2] = 0$ and $q(z) = 1 > (1 + \rho/2)\exp(-\rho/2)$).
  2. Because $q$ is odd ($q(-z) = -q(z)$), for $z < 0$ the inequality reverses orientation: $(1 + \rho/2)z \le q(z) \le (1 - \rho/2)z$ (up to the exponential factor $\exp(\pm \rho/2)$), so $(1 - \rho/2)z \le q(z)$ fails for negative $z$ (for example, at $\rho = 1, z = -1$, where $q(-1) = -1 < -1/2 = (1 - 1/2)(-1)$).
- **Lean counterexamples (`Papers/arxiv-2410.20345/Quantization.lean`)**:
  - `erratum_logQuantWith_upper_sector_false` and `erratum_logQuant_upper_sector_false`: disproves $q(z) \le (1 + \rho/2)z$ at $\rho = 1$, $z = \exp(-9/20)$ for every nearest-integer rounding rule.
  - `erratum_logQuant_upper_sector_false_forall_pos`: proves that for every $\rho > 0$, $z = \exp(-\rho/2)$ satisfies $q(z) = 1 > (1 + \rho/2)z$.
  - `erratum_logQuant_neg_sector_false`: disproves $(1 - \rho/2)z \le q(z)$ at $\rho = 1$, $z = -1$.
  - `not_forall_logQuant_sector_bound_pos` and `not_forall_logQuant_sector_bound_neg`: universal negations on $(0, \infty)$ and $(-\infty, 0)$.
- **Amended formalization**:
  - `logQuantWith_mul_self_bounds`: $\exp(-\rho/2) z^2 \le z \, q(z) \le \exp(\rho/2) z^2$ for all $z \in \mathbb{R}$ and $\rho > 0$.
  - `logQuantWith_div_mem_Icc`: $q(z)/z \in [\exp(-\rho/2), \exp(\rho/2)]$ for all $z \neq 0$ and $\rho > 0$.
  - `abs_logQuantWith_sub_le`: $|q(z) - z| \le (\exp(\rho/2) - 1)|z|$ for all $z \in \mathbb{R}$ and $\rho > 0$.

---

### 2. Matrix Factorization and Loewner Inequality in Lemma 1

- **Source location**: Section III.B, Lemma 1, Eqs. (10) and (12) (lines 234–245):
  $$M_q^0 = Q(t) M^0, \qquad \left(1 - \frac{\rho}{2}\right) M^0 \preceq M_q^0 \preceq \left(1 + \frac{\rho}{2}\right) M^0.$$
- **Note**:
  1. In the linearized dynamics Eq. (8), the quantized Laplacian block is $\overline{W}_{\theta, q} \otimes I_m = (\overline{W}_\theta \otimes I_m) Q_x(t)$, where the diagonal gain matrix $Q_x(t)$ multiplies $\overline{W}_\theta \otimes I_m$ on the **right**, not on the left (and in general $Q_x(t) \neq Q_y(t)$ when $x(t) \neq y(t)$). Left multiplication $\operatorname{diag}(q, q) M^0$ scales rows rather than columns of $\overline{W}_\theta \otimes I_m$ and differs from $M_q^0$ whenever $q$ is non-constant across agents.
  2. Neither $M^0$ nor $M_q^0$ is symmetric (even when $\overline{W}_\theta$ is symmetric, e.g., $K_2$), so the Loewner order $A \preceq B$ (positive semidefiniteness of $B - A$, or nonnegativity of the quadratic form $v^\top (B - A) v$) does not hold between $(1 \pm \rho/2) M^0$ (or $\exp(\pm \rho/2) M^0$) and $M_q^0 = M^0 \operatorname{diag}(q_x, q_y)$.
- **Lean counterexamples (`Papers/arxiv-2410.20345/PerturbationDynamics.lean`)**:
  - `erratum_lemM_left_mul_ne`: on $n = 2, m = 1$, $K_2$ with unit weight, $H = I_2$, $\rho = 1$, and $x = (\exp(-1/4), \exp(1/4))$, proves $\operatorname{diag}(q, q) M^0 \neq M_q^0$.
  - `erratum_lemM_loewner_false`: on the same system, proves both $\neg((1 - 1/2) M^0 \le M_q^0)$ and $\neg(M_q^0 \le (1 + 1/2) M^0)$ in `MatrixOrder`, with explicit test vectors $v_1, v_2$ violating both quadratic-form inequalities.
- **Amended formalization**:
  - `systemMatrix_eq_add` and `unperturbedQuantMatrix_eq_mul_diag`: exact decomposition $M_q = M_q^0 + \alpha M^1$ with right-multiplied diagonal factor $M_q^0 = M^0 \operatorname{diag}(q_x, q_y)$.
  - `diagonal_quantRatioVec_loewner`: exact Loewner bounds $\exp(-\rho/2) I_{nm} \preceq \operatorname{diag}(\operatorname{quantRatioVec} \rho \, v) \preceq \exp(\rho/2) I_{nm}$ on the symmetric positive diagonal gain matrix itself.

---

### 3. Initialization Invariant and Quantization-Bin Equilibria for Nonzero Optima

- **Source location**: Section III.B, Eq. (6) (lines 205–211) and Theorem 1 (lines 251–253):
  > *"by initializing $\mathbf{y}(0) = \mathbf{0}_{nm}$ both summations in the right-hand-side of Eqs. (3)–(4) asymptotically go to zero... the proposed dynamics Eqs. (7)–(8) converges to state $[\mathbf{x}^*; \mathbf{0}_{nm}]$"*
- **Note**:
  1. Integrating Eq. (4) over any weight-balanced digraph yields the exact conservation law
     $$\sum_{i=1}^n \bigl(y_i(t) - \nabla f_i(x_i(t))\bigr) = \sum_{i=1}^n \bigl(y_i(0) - \nabla f_i(x_i(0))\bigr) \qquad \forall t \in \mathbb{R}.$$
     Setting $y(0) = 0$ without also requiring $\sum_{i=1}^n \nabla f_i(x_i(0)) = 0$ leaves a nonzero conserved offset $-\sum_{i=1}^n \nabla f_i(x_i(0))$, making convergence to $(\mathbf{1}_n \otimes \overline{x}^*, 0)$ impossible (even without quantization). The correct invariant manifold condition is $\sum_{i=1}^n y_i(0) = \sum_{i=1}^n \nabla f_i(x_i(0))$ (for instance, $y_i(0) = \nabla f_i(x_i(0))$).
  2. Even when $\sum_{i=1}^n y_i(0) = \sum_{i=1}^n \nabla f_i(x_i(0)) = 0$ holds, when the consensus optimum $\overline{x}^* \neq 0$, distinct agent states $x_i \neq x_j$ lying in the same logarithmic quantization bin satisfy $q(x_i) = q(x_j)$ and therefore produce zero consensus coupling $-\sum_j w_{ij}^\theta (q(x_i) - q(x_j)) = 0$ in Eq. (3). Thus $(\mathbf{x}, \mathbf{0})$ with $\nabla f_i(x_i) = 0$ and $q(x_i) = q(x_j)$ is an exact stationary equilibrium of Eqs. (3)–(4) at positive distance from consensus $\mathbf{1}_n \otimes \overline{x}^*$. Consequently, for $\overline{x}^* \neq 0$, logarithmic quantization yields practical convergence to an $O(((\exp(\rho/2) - 1)/\alpha)\|\overline{x}^*\|_2)$ neighborhood of $(\mathbf{1}_n \otimes \overline{x}^*, 0)$, with exact convergence to $(0, 0)$ when $\overline{x}^* = 0$.
- **Lean counterexamples (`Papers/arxiv-2410.20345/PerturbationDynamics.lean`)**:
  - `not_tendsto_consensus_of_sum_init_ne` and `not_tendsto_consensus_of_sum_init_ne_unquantized`: prove that whenever $\sum_{i=1}^n y_i(0) \neq \sum_{i=1}^n \nabla f_i(x_i(0))$, $(x(t), y(t))$ cannot converge to $(\mathbf{1}_n \otimes \overline{x}^*, 0)$.
  - `erratum_zero_y_init_counterexample`: on $n = 2, m = 1$, $K_2$ with unit weight, and $f_0(z) = f_1(z) = \frac{1}{2}(z - 1)^2$, shows $(x(t), y(t)) \equiv (0, 0)$ is an exact solution with $y(0) = 0$ that never reaches $\overline{x}^* = 1$.
  - `erratum_bin_equilibrium_counterexample`: on $n = 2, m = 1$, $K_2$ with unit weight, $\rho = 1/4$, $f_0(z) = \frac{1}{2}(z - 19/10)^2$, and $f_1(z) = \frac{1}{2}(z - 21/10)^2$ (with unique consensus minimizer $\overline{x}^* = 2$), shows $(x(t), y(t)) \equiv ((19/10, 21/10), 0)$ is an exact solution of Eqs. (3)–(4) satisfying both $y(0) = 0$ and $y_i(0) = \nabla f_i(x_i(0))$ for all $i$, yet $x_0(t) \equiv 19/10 \neq 2$ for all $t$.
- **Amended formalization (`Papers/arxiv-2410.20345/SwitchedConvergence.lean`)**:
  - `unquantized_switched_exp_convergence`: global exponential convergence to $(\mathbf{1}_n \otimes \overline{x}^*, 0)$ under $\sum_{i=1}^n y_i(0) = \sum_{i=1}^n \nabla f_i(x_i(0))$.
  - `logQuant_practical_and_origin_convergence`: under $\sum_{i=1}^n y_i(0) = \sum_{i=1}^n \nabla f_i(x_i(0))$, proves exponential decay into an explicit $O(((\exp(\rho/2) - 1)/\alpha)^2 \|\overline{x}^*\|_2^2)$ neighborhood of $(\mathbf{1}_n \otimes \overline{x}^*, 0)$ for sufficiently small $\alpha$ and $\rho$, and exact global exponential convergence to $(0, 0)$ when $\overline{x}^* = 0$.

---

### 4. Non-Convex Local Hessians at Large $\rho$ and Non-Euclidean Lyapunov Geometry in Theorem 1

- **Source location**: Section III.B, Theorem 1 (lines 251–253) and Steps I–III of its proof (Eqs. (14)–(22), lines 279–375).
- **Note**:
  1. *Locally non-convex Hessians under large $\rho \in (0, 2)$*: Assumption 1 allows indefinite local Hessians $H_i$ provided $\sum_{i=1}^n H_i \succ 0$. In the quantized system matrix $M_q$, the $(2, 2)$ block couples $H_i$ with $Q(t)$ and $\overline{W}_\theta Q(t)$. When $H_0 < 0 < H_1$ with $H_0 + H_1 > 0$ and $\rho$ is not sufficiently small (e.g. $\rho = 1 < 2$), the quantization gains $q_0 = \exp(-9/20) < 1 < \exp(9/20) = q_1$ weight the negative local Hessian more heavily than the positive one in the trace/characteristic polynomial of $M_q$, creating a strictly positive real eigenvalue $\lambda > 0$ for every $\alpha \in (0, 1/10)$ (and the unscaled left eigenvectors $V^\top$ in Eq. (14) are not left eigenvectors of $M_q^0 = M^0 \operatorname{diag}(q_x, q_y)$ when $q_x \neq q_y$).
  2. *Unweighted Euclidean Lyapunov function Eq. (22)*: Even in the unquantized, uniformly strongly convex case ($q \equiv 1$, $H_i \succ 0$), the system matrix $M$ is non-normal (because of the off-diagonal $-\alpha I_{nm}$ and $H(\overline{W}_\theta \otimes I_m)$ blocks), so the unweighted Euclidean quadratic form $U(\delta) = \frac{1}{2}\delta^\top \delta$ does not satisfy $\delta^\top M \delta \le \max_j \operatorname{Re}(\lambda_{2,j}) \delta^\top \delta$ (Eq. (22)) and can have strictly positive time derivative $\dot{U}(\delta) = \delta^\top M \delta > 0$.
- **Lean counterexamples (`Papers/arxiv-2410.20345/PerturbationDynamics.lean`)**:
  - `erratum_nonconvex_pos_eigenvalue_counterexample`: on $n = 2, m = 1$, $K_2$ with unit weight, $\rho = 1 \in (0, 2)$, $H_0 = -1$, $H_1 = 6/5$ (so $H_0 + H_1 = 1/5 > 0$), and $x = (\exp(9/20), \exp(-9/20))$, proves that for every $\alpha \in (0, 1/10)$, $M_q$ has a real eigenvalue $\lambda > 0$.
  - `erratum_euclidean_lyapunov_pos_quad_form`: on $n = 2, m = 1$, $K_2$ with unit weight, $H = 10 I_2$, $\alpha = 1/10$, and $\delta = (-1, 1, 1, -1)$, proves $\delta^\top M \delta = 151/5 > 0$.
- **Amended formalization (`Papers/arxiv-2410.20345/LyapunovStability.lean`, `Papers/arxiv-2410.20345/SwitchedConvergence.lean`)**:
  - `commonLyapunov` and `exists_common_lyapunov_decay_bound`: replaces the unweighted Euclidean norm with the weighted block-coordinate quadratic Lyapunov function
    $$V_\varepsilon(\delta x, \delta y) = n \|\overline{\delta x}\|_2^2 + \|\delta x_\perp\|_2^2 + \varepsilon \|r\|_2^2, \qquad r_i = \delta y_i - \frac{1}{n}\sum_{j=1}^n H_j \delta x_j,$$
    on the invariant subspace $\sum_{i=1}^n (\delta y_i - H_i \delta x_i) = 0$, proving uniform exponential decay across arbitrary switching topologies for small $\alpha > 0$ whenever $\sum_{i=1}^n H_i \succ 0$ (including locally non-convex $H_i$).
  - `systemMatrix_unquantized_eigenvalue_re_lt_zero`: deduces from `exists_common_lyapunov_decay_bound` that for sufficiently small $\alpha > 0$, every nonzero complex eigenvalue $\mu$ of the unquantized system matrix $M$ satisfies $\operatorname{Re}(\mu) < 0$.
  - `logQuant_practical_and_origin_convergence`: requires $\rho \in (0, \rho_0(\alpha)]$ sufficiently small relative to $\alpha$ (which eliminates the large-$\rho$ non-convex instability) and establishes switched convergence for quadratic objectives with $\sum_{i=1}^n H_i \succ 0$, instantiated on locally non-convex costs in `directedCycle3_heterogeneousQuadCost_origin_exp_convergence`.

## Source & Attribution

- **Title**: *Logarithmically Quantized Distributed Optimization over Dynamic Multi-Agent Networks*
- **Author(s)**: Mohammadreza Doostmohammadian, Sérgio Pequito
- **Copyright**: Copyright © 2024 Mohammadreza Doostmohammadian, Sérgio Pequito (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20345 (`arXiv:2410.20345v1`); LCSS Journal 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean declarations in `Papers/arxiv-2410.20345.lean` and `Papers/arxiv-2410.20345/*.lean` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external pillar axioms.

- **Exact formalized results (amended statements)**:
  - Scalar logarithmic and uniform quantizers (`Quantization.lean`), exact multiplicative sector bounds $q(z)/z \in [\exp(-\rho/2), \exp(\rho/2)]$, near-zero relative error decay, and uniform-quantizer deadzone error lower bounds.
  - Weighted directed graphs, weight balance, strong connectivity, algebraic connectivity, quantized Laplacian spectral gap (`ProblemAndGraphs.lean`), and consensus optimization optimality and uniqueness under aggregate Hessian positive definiteness.
  - Continuous-time distributed gradient-tracking ODEs (`PerturbationDynamics.lean`), conserved gradient-tracking sum invariants, linearized block-matrix perturbation factorization $M_q = M_q^0 + \alpha M^1$ with $M_q^0 = M^0 \operatorname{diag}(q_x, q_y)$, and formal counterexamples to four statement discrepancies in `arXiv:2410.20345v1` (detailed in `## Formalization Notes`).
  - Block coordinate decomposition, common quadratic Lyapunov function $V_\varepsilon$ on the invariant gradient-tracking manifold, uniform Lyapunov decay across arbitrary finite families of strongly connected weight-balanced digraphs under $\sum_{i=1}^n H_i \succ 0$, and left-half-plane spectral stability $\operatorname{Re}(\mu) < 0$ for all nonzero eigenvalues of the unquantized system matrix (`LyapunovStability.lean`).
  - Continuous-time switched trajectory convergence (`SwitchedConvergence.lean`) for quadratic local objectives (including locally non-convex quadratic costs with $\sum_{i=1}^n H_i \succ 0$) under arbitrary switching signals $\theta : \mathbb{R} \to \operatorname{Fin} M$ when $\sum_{i=1}^n y_i(0) = \sum_{i=1}^n \nabla f_i(x_i(0))$: global exponential convergence in the unquantized case, practical exponential convergence into an explicit $O(((\exp(\rho/2) - 1)/\alpha)^2 \|\overline{x}^*\|_2^2)$ neighborhood under logarithmic quantization, and exact global exponential origin convergence when $\overline{x}^* = 0$, together with concrete non-vacuous witnesses on `directedCycle3`.
  - Twice-differentiable smooth hinge-loss SVM formulation (`DistributedSVM.lean`), uniform $\mu^{-1}\log 2$ approximation to the hinge loss, verification of aggregate Hessian positive definiteness and uniform upper bounds, a concrete 3-agent 2D SVM witness ($C = 40, \mu = 2, \rho = 1/4, \nu^* = 0$), and logarithmic vs. uniform quantization error comparison at $\rho = 1/8$.
- **Explicit scope boundaries**:
  - Trajectory-level switched ODE convergence in `SwitchedConvergence.lean` is proved for quadratic local objectives (where local Hessians are state-independent); for general non-quadratic $C^2$ objectives such as the smooth hinge-loss SVM cost, the formalization verifies Assumption 1 (`DistributedSVM.lean`) and the linearized common-Lyapunov / eigenvalue bounds (`LyapunovStability.lean`), consistent with the paper's Section V remark that convergence rates for general nonlinear costs under logarithmic quantization remain open.
  - Numerical Monte Carlo trajectory simulations in Section IV (20-agent random Erdős–Rényi networks in Figs. 1–4) are represented analytically by exact 3-agent 2D benchmark witnesses rather than numerical ODE integration.

## Section-to-Module Mapping

| Paper Section (`arXiv:2410.20345v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II: Problem (1), Assumptions 1–2 | `Papers/arxiv-2410.20345/ProblemAndGraphs.lean` | `WeightedDigraph`, `IsWeightBalanced`, `IsStronglyConnected`, `algebraicConnectivity_pos`, `quantizedLaplacian_eigenvalue_re_le`, `IsSmoothCost`, `HasAggregatePosDefHessian`, `HasUniformHessianUpperBound`, `isConsensusMinimizer_iff_sum_grad_eq_zero`, `eq_of_isConsensusMinimizer` |
| Section III.A: Quantized dynamics Eqs. (3)–(5) | `Papers/arxiv-2410.20345/Quantization.lean`, `Papers/arxiv-2410.20345/PerturbationDynamics.lean` | `logQuantWith`, `logQuant`, `logQuantGain`, `logQuantWith_mul_self_bounds`, `abs_logQuantWith_sub_le`, `logQuantAgent`, `IsLogQuantDynamicsSolution`, `IsUnquantizedDynamicsSolution` |
| Section III.B: Invariant Eq. (6), Lemma 1, Theorem 1 | `Papers/arxiv-2410.20345/PerturbationDynamics.lean`, `Papers/arxiv-2410.20345/LyapunovStability.lean`, `Papers/arxiv-2410.20345/SwitchedConvergence.lean` | `sum_sub_gradVec_const_of_isLogQuantDynamicsSolution`, `systemMatrix_eq_add`, `unperturbedQuantMatrix_eq_mul_diag`, `commonLyapunov`, `exists_common_lyapunov_decay_bound`, `systemMatrix_unquantized_eigenvalue_re_lt_zero`, `unquantized_switched_exp_convergence`, `logQuant_practical_and_origin_convergence`, `directedCycle3_weightedQuadCost_exp_convergence` |
| Section IV: Distributed SVM Eqs. (23)–(24) & uniform quantizer | `Papers/arxiv-2410.20345/DistributedSVM.lean`, `Papers/arxiv-2410.20345/Quantization.lean` | `smoothHingeLoss`, `distributedSVM_consensus_approx`, `distributedSVM_hasAggregatePosDefHessian`, `distributedSVM_hasUniformHessianUpperBound`, `section_iv_svm_witness`, `uniQuant`, `uniQuant_deadzone_error`, `svm_quantizer_comparison_at_eighth` |
| Umbrella export | `Papers/arxiv-2410.20345.lean` | Re-exports all six submodules above |
