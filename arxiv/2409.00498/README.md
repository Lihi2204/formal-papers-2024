# An Optimal Control Approach for Inverse Problems with Deep Learnable Regularizers (`arXiv:2409.00498v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wanyu Bian, *An Optimal Control Approach for Inverse Problems with Deep Learnable Regularizers* (`ref.tex`, `arXiv:2409.00498v1`). All declarations reside in `namespace Papers.arxiv_2409_00498` and are proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies and sign/indexing conventions observed while formalizing Wanyu Bian, *An Optimal Control Approach for Inverse Problems with Deep Learnable Regularizers* (`ref.tex`, `arXiv:2409.00498v1`). Each item includes a formal Lean 4 counterexample and exact characterization in `namespace Papers.arxiv_2409_00498`.

### 1. Pointwise vs. Integral Hamiltonian Maximization for Constant Parameters (Section 3, Theorem 3.1)

- **Compiled source statement**: In Section 3 (Theorem 3.1), the informal statement of Pontryagin's Maximum Principle writes the pointwise maximization condition
  $$H(\mathbf{x}^*(t); \mathbf{p}^*(t); \theta^*) = \max_{\theta} H(\mathbf{x}^*(t); \mathbf{p}^*(t); \theta)$$
  for $t \in [0, T]$ alongside `(ODE)` and `(ADJ)`.
- **Mathematical analysis**: In Problem `(P)` (Section 2), the control parameter $\theta \in \Theta$ is constant in time rather than a time-varying control $u(t)$. For a time-independent parameter $\theta^* \in \Theta$ minimizing $J(\theta) = \Phi(\mathbf{x}(T)) + \int_0^T r(\mathbf{x}(t), \theta)\,dt$ over a convex set $\Theta$, the first-order necessary condition derived from the continuous-time adjoint gradient identity (`hasDerivAt_paramControlCost_ray`) is the integral variational inequality
  $$\forall \theta \in \Theta, \qquad \left\langle \int_0^T \nabla_\theta H(\mathbf{x}^*(t); \mathbf{p}^*(t); \theta^*)\,dt,\; \theta - \theta^* \right\rangle \le 0$$
  (`pontryagin_maximum_principle`), which reduces to $\int_0^T \nabla_\theta H(\mathbf{x}^*(t); \mathbf{p}^*(t); \theta^*)\,dt = 0$ when $\Theta$ is the full space (`pontryagin_maximum_principle_univ`). Pointwise maximization at every instant $t \in [0, T]$ implies integral maximization (`pontryagin_integral_max_of_pointwise_max`), but need not hold at a global minimizer $\theta^*$ when instantaneous contributions cancel across $[0, T]$.
- **Lean formalization**: `erratum_pmp_pointwise_max_counterexample` (`PontryaginMSA.lean`) constructs an explicit smooth quadratic control problem on `EuclideanSpace ℝ (Fin 1)` with horizon $T = 2$ where $\theta^* = 0$ is the unique global minimizer of Problem `(P)` and satisfies `(ODE)`, `(ADJ)`, and $\int_0^2 \nabla_\theta H = 0$, yet $H(\mathbf{x}^*(0); \mathbf{p}^*(0); 0) < H(\mathbf{x}^*(0); \mathbf{p}^*(0); e_0)$.

### 2. Running-Cost Parameter Gradient Term in $\nabla_\theta H$ (Section 3, Eq. (3) vs. Section 4.2)

- **Compiled source statement**: Section 3 (Eq. (3)) defines the Hamiltonian by $H(\mathbf{x}; \mathbf{p}; \theta) = \mathbf{p}^\top f(\mathbf{x}, \theta) - r(\mathbf{x}, \theta)$. In Section 4.2, the text states $\nabla_\theta H(\mathbf{x}, \mathbf{p}, \theta) = \mathbf{p}^\top \nabla_\theta f(\mathbf{x}, \theta)$.
- **Mathematical analysis**: Differentiating $H(\mathbf{x}; \mathbf{p}; \theta) = \langle \mathbf{p}, f(\mathbf{x}, \theta)\rangle - r(\mathbf{x}, \theta)$ with respect to $\theta$ yields
  $$\nabla_\theta H(\mathbf{x}; \mathbf{p}; \theta) = (D_\theta f(\mathbf{x}, \theta))^* \mathbf{p} - \nabla_\theta r(\mathbf{x}, \theta)$$
  (`gradient_controlHamiltonian_param`). The simplified formula $(D_\theta f(\mathbf{x}, \theta))^* \mathbf{p}$ holds if and only if $\nabla_\theta r(\mathbf{x}, \theta) = 0$ (`gradient_controlHamiltonian_param_eq_adjoint_iff`), which is automatic whenever $r(\mathbf{x}, \theta) = r_0(\mathbf{x})$ depends only on the state (`gradient_controlHamiltonian_param_stateOnly`), but fails when $r$ includes a parameter regularizer such as weight decay $r(\mathbf{x}, \theta) = \frac{1}{2}\|\theta\|^2$.
- **Lean formalization**: `erratum_hamiltonian_param_gradient_counterexample` (`VariationalFlow.lean`) provides a smooth variational gradient-flow witness on `EuclideanSpace ℝ (Fin 1)` with $r(x, \theta) = \frac{1}{2}\|\theta\|^2$ and $\theta \neq 0$ where $\nabla_\theta H(x; p; \theta) \neq (D_\theta f(x, \theta))^* p$.

### 3. Backward Parameter ODE Sign Convention (Section 4.2, Eq. (5) and Eq. (7) vs. Section 4.1, Eq. (4))

- **Compiled source statement**: Section 4.1, Eq. (4) defines the gradient-ascent MSA update $\theta^k = \theta^{k-1} + \eta_k \nabla_\theta \int_0^T H(\mathbf{x}^k(t), \mathbf{p}^k(t), \theta^{k-1})\,dt$. Section 4.2, Eq. (5) writes the backward ODE $\frac{d\overline{\theta}^k(t)}{dt} = \eta_k \nabla_\theta H(\mathbf{x}^k(t), \mathbf{p}^k(t), \overline{\theta}^k(T))$ with $\overline{\theta}^k(T) = \theta^{k-1}$, and Eq. (7) evaluates $\overline{\theta}^k(0) = \theta^{k-1} + \eta_k \int_T^0 \nabla_\theta H\,dt$.
- **Mathematical analysis**: Because $\int_T^0 g(t)\,dt = -\int_0^T g(t)\,dt$, integrating $\frac{d\overline{\theta}^k}{dt} = +\eta_k \nabla_\theta H$ from $T$ to $0$ yields $\overline{\theta}^k(0) = \theta^{k-1} - \eta_k \int_0^T \nabla_\theta H\,dt$ (`backwardParamTraj_zero`), whereas matching the $+\eta_k \int_0^T \nabla_\theta H\,dt$ ascent step in Eq. (4) (and Algorithm 3, Line 9) corresponds to $\frac{d\overline{\theta}^k}{dt} = -\eta_k \nabla_\theta H$ (`backwardParamTrajRev_zero_eq_gradientAscentMSAStep`).

### 4. Discretized Co-State Update Sign and Outer-Loop Index (Section 4.4, Algorithm 3)

- **Compiled source statement**: In Algorithm 3, for $t = T - 1, T - 2, \dots, 0$, Line 10 writes
  $$\mathbf{p}^k_t = \mathbf{p}^k_{t+1} - \nabla_{\mathbf{x}} H(\mathbf{x}^k_t, \mathbf{p}^k_{t+1}, \overline{\theta}^k_t),$$
  and Line 12 inside `for k = 1, 2, ..., K` writes $\theta^{k+1} = \overline{\theta}^{k+1}_0$.
- **Mathematical analysis**:
  1. Discretizing the continuous co-state equation $\dot{\mathbf{p}}^k(t) = -\nabla_{\mathbf{x}} H(\mathbf{x}^k(t), \mathbf{p}^k(t), \overline{\theta}^k(t))$ (Algorithm 2, Line 4) backward across step $-\tau_k$ gives $\mathbf{p}^k_t = \mathbf{p}^k_{t+1} + \tau_k \nabla_{\mathbf{x}} H(\mathbf{x}^k_t, \mathbf{p}^k_{t+1}, \overline{\theta}^k_t)$ (`verletBackwardStep`), which coincides in the frozen-control limit with the exact discrete adjoint recurrence (`discreteAdjointTraj`) and discrete back-propagation (`gradient_discreteControlCost`, `frozenBackwardSweep_eq_gradient_descent`). At $N = 1$ with $\tau = 1$, only the terminal co-state $\mathbf{p}_1 = -\nabla \Phi(\mathbf{x}_1)$ enters the single control update (`verletBackwardSweepLiteral_one_step_eq_gradient_descent`), whereas for $N \ge 2$ the minus sign in Line 10 changes $\mathbf{p}_1$ and causes the parameter update to diverge from $-\nabla_\theta J_N(\theta)$.
  2. In Line 12, since the $k$-th iteration reads $\theta^{k-1}$ (Lines 5 and 7) to compute $\overline{\theta}^k_0$ and the algorithm outputs $\theta^K$ (Line 14), the $k$-th assignment is $\theta^k = \overline{\theta}^k_0$ (`discretizedMSAStep`, `discretizedMSAIter`), matching Algorithm 2, Line 5.
- **Lean formalization**: `erratum_discretized_costate_sign_counterexample` (`TimeDiscretization.lean`) constructs a smooth quadratic variational instance on `EuclideanSpace ℝ (Fin 1)` with $N = 2$ and $\tau = 1$ satisfying all standing hypotheses where `verletBackwardSweepLiteral` disagrees strictly with both `discreteAdjointTraj` at $t = 1$ and exact discrete gradient descent $\theta - \eta \nabla_\theta J_2(\theta)$ at $t = 0$.

## Source & Attribution

- **Title**: *An Optimal Control Approach for Inverse Problems with Deep Learnable Regularizers*
- **Author(s)**: Wanyu Bian
- **Copyright**: Copyright © 2024 Wanyu Bian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.00498 (`arXiv:2409.00498v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled mathematical sections, definitions, algorithms, and theorems of `ref.tex` (`arXiv:2409.00498v1`):

1. **Variational Inverse Problem & Gradient Flow (Section 2)**:
   - Variational energy functional $\mathcal{E}(x; \theta) = \mathcal{D}(x, b) + \lambda \mathcal{R}(x; \theta)$ (`variationalEnergy`) and quadratic linear-measurement fidelity $\mathcal{D}(x, b) = \frac{1}{2}\|A x - b\|^2$ (`quadraticFidelity`), including convexity (`convexOn_quadraticFidelity`), $C^\infty$ smoothness, Riesz gradient formulas (`gradient_quadraticFidelity`, `gradient_variationalEnergy_quadraticFidelity`), and global Lipschitz gradient bounds (`norm_gradient_quadraticFidelity_sub_le`).
   - Autonomous gradient-flow ODE $\dot{x}(t) = f(x(t), \theta) := -\nabla_x \mathcal{E}(x(t); \theta)$ (`gradientFlowField`, `gradientFlowTraj`), global existence and uniqueness on $\mathbb{R}$ and $[0, T]$ (`existsUnique_gradientFlow_global`, `existsUnique_gradientFlow_on_Icc`), and instantaneous/integral energy dissipation laws (`energy_sub_eq_neg_integral_norm_gradient_sq`, `energy_le_of_gradientFlow`, `energy_eq_initial_iff_gradient_eq_zero`).
   - Bolza parameter-learning control objective $J(\theta) = \Phi(x(T)) + \int_0^T r(x(t), \theta)\,dt$ (`paramControlCost`).

2. **Pontryagin's Maximum Principle & Adjoint Sensitivity (Section 3)**:
   - Pontryagin control Hamiltonian $H(x; p; \theta) = \langle p, f(x, \theta)\rangle - r(x, \theta)$ (`controlHamiltonian`) and partial gradients in co-state, state, and parameter (`gradient_controlHamiltonian_costate`, `gradient_controlHamiltonian_state`, `gradient_controlHamiltonian_param`).
   - Global existence and uniqueness on $[0, T]$ for forward and backward time-dependent state-Lipschitz ODEs (`existsUnique_timeDepODE_forward`, `existsUnique_timeDepODE_backward`), continuous-time co-state trajectory $p(t)$ solving $\dot{p}(t) = -\nabla_x H(x(t); p(t); \theta)$ with $p(T) = -\nabla\Phi(x(T))$ (`adjointTraj`), and the continuous-time adjoint directional derivative identity (`hasDerivAt_paramControlCost_ray`).
   - First-order Pontryagin necessary optimality conditions for constant-parameter Bolza control over convex admissible sets $\Theta$ (`pontryagin_maximum_principle`) and unconstrained $\Theta = \mathrm{univ}$ (`pontryagin_maximum_principle_univ`), together with the integral maximization corollary (`pontryagin_integral_max_of_pointwise_max`).

3. **Continuous-Time Method of Successive Approximations (Sections 4.1–4.3)**:
   - Continuous-time gradient-ascent MSA step (`gradientAscentMSAStep`) and its equivalence to the continuous-time adjoint directional derivative (`gradientAscentMSAStep_eq_adjoint_directional`).
   - Reverse-time parameter ODE (`backwardParamTraj`, `backwardParamTrajRev`), 2-component reverse augmented state system (`augmentedReverseTraj`, `augmentedReverseTraj_eq_pair`), and 3-component reverse augmented state equivalence (`tripleReverseTraj_eq`).
   - Coupled continuous-time backward control flow (`backwardControlFlowTraj`, `backwardControlFlowMSAStep`, `backwardControlFlowTraj_zero_snd_eq_integral`) and an explicit witness illustrating initial-state mismatch when reversing the state trajectory under time-varying control (`erratum_backward_control_flow_state_mismatch`).

4. **Time Discretization & Symplectic Backward Verlet Sweep (Section 4.4)**:
   - Explicit forward Euler discretization (`eulerForwardStep`, `eulerForwardTraj`) and quantitative $O(\tau)$ global convergence (`norm_eulerForwardTraj_sub_le`, `tendsto_eulerForwardTraj_gradientFlowTraj`).
   - Discrete Bolza objective (`discreteControlCost`), exact discrete adjoint trajectory (`discreteAdjointTraj`), and exact discrete back-propagation gradient (`hasGradientAt_discreteControlCost`, `gradient_discreteControlCost`).
   - Symplectic backward Verlet sweep (`verletBackwardStep`, `verletBackwardSweep`, `discretizedMSAStep`, `discretizedMSAIter`) and exact gradient-descent equivalence in the frozen-control limit (`frozenBackwardSweep_eq_gradient_descent`).

5. **Deep Learnable CNN Regularizer & End-to-End Instantiation (Section 5)**:
   - Scalar $\log\cosh$ sparsity density and asymptotic approximations (`logCosh`, `tendsto_logCosh_sub_atTop`, `isLittleO_logCosh_sub_half_sq`), vector sparsity penalty (`logCoshPenalty`), smooth SiLU activation (`silu`, `siluMap`), zero-padded 2D $3 \times 3$ multi-channel discrete convolution (`conv2d3x3`), and bias-free $(m + 2)$-layer CNN regularizer (`cnnFeatureMap`, `cnnRegularizer`, `exists_lipschitz_gradient_cnnRegularizer`).
   - End-to-end instantiation on `FeatureMap H W 1` and `CnnWeights d m`: global existence and uniqueness of the continuous CNN reconstruction gradient flow (`cnnStateTraj`), energy dissipation, uniform parameter continuity (`tendstoUniformlyOn_cnnStateTraj_param`, `continuous_cnnStateTraj_param`), Euler convergence, discrete back-propagation, coercive global existence of optimal CNN parameters (`exists_isMinOn_cnnParamControlCost`, `exists_isMinOn_univ_cnnParamControlCost_weightDecay`), and a non-degenerate 72-parameter 3-layer 2D reconstruction witness (`exists_threeLayer_cnn_strict_dissipation_and_optimal_weights`).

## Module Structure

- [`Papers/arxiv_2409_00498.lean`](Papers/arxiv_2409_00498/): Root umbrella importing all six formalization modules.
- [`Papers/arxiv_2409_00498/VariationalFlow.lean`](Papers/arxiv_2409_00498/VariationalFlow.lean): Variational energy, quadratic fidelity, autonomous gradient-flow ODE, energy dissipation, Bolza control cost, and Pontryagin Hamiltonian.
- [`Papers/arxiv_2409_00498/AdjointSensitivity.lean`](Papers/arxiv_2409_00498/AdjointSensitivity.lean): Time-dependent Lipschitz ODE solvers, continuous-time co-state trajectory, and continuous-time adjoint directional derivative.
- [`Papers/arxiv_2409_00498/PontryaginMSA.lean`](Papers/arxiv_2409_00498/PontryaginMSA.lean): Pontryagin's Maximum Principle and continuous-time MSA with reverse augmented state and backward control flow.
- [`Papers/arxiv_2409_00498/TimeDiscretization.lean`](Papers/arxiv_2409_00498/TimeDiscretization.lean): Forward Euler convergence, discrete back-propagation adjoint theorem, and backward Verlet sweep.
- [`Papers/arxiv_2409_00498/Regularizer.lean`](Papers/arxiv_2409_00498/Regularizer.lean): $\log\cosh$ sparsity penalty, SiLU activation, 2D $3 \times 3$ convolution, and $(m + 2)$-layer bias-free CNN regularizer.
- [`Papers/arxiv_2409_00498/CnnVariationalFlow.lean`](Papers/arxiv_2409_00498/CnnVariationalFlow.lean): End-to-end CNN variational gradient flow, parameter continuity, discrete back-propagation, optimal weight existence, and 3-layer benchmark.
