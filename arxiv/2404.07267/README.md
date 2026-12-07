# Closed-Loop Model Identification and MPC-based Navigation of Quadcopters: A Case Study of Parrot Bebop 2

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical modeling, system discretization, steady-state-aware Model Predictive Control (MPC) design, recursive feasibility, closed-loop stability, and navigation trajectories from `arXiv:2404.07267v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Mohsen Amiri and Mehdi Hosseinzadeh, *"Closed-Loop Model Identification and MPC-based Navigation of Quadcopters: A Case Study of Parrot Bebop 2"*, `arXiv:2404.07267v1` (2024), together with compiling Lean 4 counterexamples on genuine carriers and the repaired formal statements.

---

### 1. Missing Input Gain Factor in the Analytical Step Response (Section 2.2, Eq. `(6)`)

- **Source location**: `arXiv:2404.07267v1`, Section 2.2 (*Parameter Identification*), Equation `(6)` (p. 3).
- **Note**: For the decoupled translational position model $\ddot{p}_x + \alpha_x \dot{p}_x = \beta_x u_x$ with $p_x(0) = \dot{p}_x(0) = 0$ and constant control input $u_x(t) = \sigma > 0$, Equation `(6)` writes
  $$p_x(t) = \frac{\sigma}{\alpha_x} t + \frac{\sigma}{\alpha_x^2}\left(e^{-\alpha_x t} - 1\right), \quad t \ge 0,$$
  omitting the input gain factor $\beta_x$. Differentiating twice gives $\ddot{p}_x(t) + \alpha_x \dot{p}_x(t) = \sigma$, which disagrees with $\beta_x \sigma$ whenever $\beta_x \neq 1$ and $\sigma \neq 0$ (in particular, for the identified Parrot Bebop 2 parameter $\beta_x = -5.4779$ in Table 2).
- **Lean counterexample**: `Papers.arxiv_2404_07267.bebop2_unscaled_stepInputPosition_ne` in `Papers/arxiv_2404_07267/QuadcopterModel.lean` proves that `stepInputPosition bebop2Params.αx 1 0.05` satisfies $\ddot{p}_x(0) + \alpha_x \dot{p}_x(0) \neq \beta_x \cdot 0.05$.
- **Amended formalization**: `Papers.arxiv_2404_07267.stepInputPosition` defines
  $$p(t) = \frac{\beta \sigma}{\alpha} t + \frac{\beta \sigma}{\alpha^2}\left(e^{-\alpha t} - 1\right),$$
  and `Papers.arxiv_2404_07267.stepInputPosition_ode` and `Papers.arxiv_2404_07267.isSecondOrderPositionTrajectory_stepInput` verify $\ddot{p}(t) + \alpha \dot{p}(t) = \beta \sigma$ for all $t \in \mathbb{R}$.

---

### 2. Steady-State Output Reachability Under Controllability Alone (Section 3.2, Footnote 1)

- **Source location**: `arXiv:2404.07267v1`, Section 3.2 (*Control Structure*), Footnote 1 (p. 4).
- **Note**: Footnote 1 asserts that since $(A_d, B_d)$ is controllable, for any given reference $r$ there exist a steady state $\mathbf{x}_f$ and steady input $\mathbf{u}_f$ such that $\mathbf{x}_f = A_d \mathbf{x}_f + B_d \mathbf{u}_f$ and $r = C_d \mathbf{x}_f$. Controllability of $(A_d, B_d)$ alone guarantees surjectivity of $(x_f, u_f) \mapsto (I - A_d)x_f - B_d u_f$, but does not prevent $C_d$ from vanishing on $\ker[I - A_d \;\; -B_d]$ (an invariant zero at $z = 1$, or an output matrix aligned with steady-state zero directions such as velocities).
- **Lean counterexamples**:
  - `Papers.arxiv_2404_07267.bebop2_controllable_not_surjective_steadyOutput` in `Papers/arxiv_2404_07267/QuadcopterMPC.lean` pairs the controllable Parrot Bebop 2 pair `(bebop2Ad, bebop2Bd)` with the full-row-rank velocity output matrix $C_{\mathrm{vel}}$, proving that every equilibrium satisfies $C_{\mathrm{vel}} x_f = 0 \neq [1, 0, 0]^\top$.
  - `Papers.arxiv_2404_07267.controllable_observable_no_steadyState_counterexample` in `Papers/arxiv_2404_07267/QuadcopterNavigation.lean` exhibits a minimal 2-state, 1-input, 1-output LTI system $(A_{\mathrm{ex}}, B_{\mathrm{ex}}, C_{\mathrm{ex}})$ that is both Kalman controllable and Kalman observable, yet every equilibrium satisfies $C_{\mathrm{ex}} x_f = 0 \neq 1$.
- **Amended formalization**: `Papers.arxiv_2404_07267.exists_steadyState_of_parametrization` establishes existence of $(x_f, u_f)$ for every $r$ under an invariant-subspace parametrization $A M + B W = M$, $C M = L$ with $L$ surjective, and `Papers.arxiv_2404_07267.existsUnique_steadyState_bebop2` establishes both existence and uniqueness of $(x_f, u_f) = (M r, 0)$ for the Parrot Bebop 2 position output matrix `bebop2Cd`.

---

### 3. Extra Input Matrix Factor in the Terminal Control Rollout Formula (Section 3.4, Eq. `(12)` and Theorem 3.1 Proof)

- **Source location**: `arXiv:2404.07267v1`, Section 3.4 (*Determining the Terminal Constraint Set $\Omega$*), Equation `(12)` and Section 3.5, proof of Theorem 3.1 (p. 5).
- **Note**: For $W = 0$ and $A_d M = M$, expanding $\hat{u}(\omega \mid x, \theta) = K\bigl((A_d + B_d K)^\omega x - (A_d + B_d K)^\omega M \theta\bigr)$ via the telescoping identity
  $$(A_d + B_d K)^\omega M \theta = \sum_{j=0}^{\omega - 1} (A_d + B_d K)^j B_d K M \theta + M \theta$$
  yields
  $$\hat{u}(\omega \mid x, \theta) = K(A_d + B_d K)^\omega x - K \sum_{j=0}^{\omega - 1} (A_d + B_d K)^j B_d K M \theta - K M \theta.$$
  Equation `(12)` (and the corresponding expansion in the proof of Theorem 3.1) writes the final subtracted term as $-B_d K M \theta$ instead of $-K M \theta$. On the 6-state, 3-input quadcopter system, $B_d K M \theta \in \mathbb{R}^6$ does not match the $\mathbb{R}^3$ codomain of $\hat{u}$, and even on a compatible 1-state, 1-input system with $B_d \neq 1$ and $K M \theta \neq 0$ the scalar values differ.
- **Lean counterexample**: `Papers.arxiv_2404_07267.terminalPredControl_missing_B_counterexample` in `Papers/arxiv_2404_07267/QuadcopterNavigation.lean` evaluates both expressions at $\omega = 1, x = 0, \theta = 1$ on the well-posed 1-state plant `scalarErratumPlant` ($A = 1, B = 2, Q_x = 4/3, Q_u = 4, Q_N = 2$), showing that the formula with $-B K M \theta$ gives $4/9$ whereas `SteadyStateMPC.terminalPredControl scalarErratumPlant 1 0 1` equals $1/9$.
- **Amended formalization**: `SteadyStateMPC.terminalPredControl_eq_sum_of_W_eq_zero` in `PaperLib/Optimization/Control/SteadyStateMPC/Defs.lean` establishes the exact telescoping identity with $-K M \theta$.

---

### 4. Direct Target Substitution in the Proof of Closed-Loop Stability (Section 3.5, Theorem 3.2 and Eq. `(18)`)

- **Source location**: `arXiv:2404.07267v1`, Section 3.5 (*Theoretical Properties*), proof of Theorem 3.2, Equation `(18)` (p. 6).
- **Note**: At step $k \ge k^\dagger$ where $x(k) = M \theta^*(k)$ and $\mathbf{u}^*(k) = \mathbf{0}$, Equation `(18)` invokes global optimality of $(\theta^*(k), \mathbf{u}^*(k))$ at $x(k)$ to write
  $$J\bigl(\theta^*(k), \mathbf{u}^*(k) \mid x(k)\bigr) \le J\bigl(r, \mathbf{u}^*(k) \mid x(k)\bigr),$$
  substituting $\theta = r$ directly without modifying $\mathbf{u}^*(k) = \mathbf{0}$. However, feasibility of $(r, \mathbf{0})$ at $x(k) = M \theta^*(k)$ requires $(\hat{x}(N \mid k), r) = (M \theta^*(k), r) \in \Omega$, which fails whenever $r - \theta^*(k)$ is large enough that $-K M (r - \theta^*(k)) \notin \mathcal{U}$.
- **Lean counterexample**: `Papers.arxiv_2404_07267.bebop2MPC_direct_target_substitution_infeasible` in `Papers/arxiv_2404_07267/QuadcopterNavigation.lean` proves on the full Parrot Bebop 2 plant `bebop2MPCPlant` that at steady state $(x, \mathbf{u}) = (0, 0)$, there exists $r \in \mathbb{R}^3$ for which `(r, 0)` violates `(0, r) ∈ bebop2TerminalSet` (`¬ SteadyStateMPC.IsFeasible bebop2MPCPlant 0 r 0`), via injectivity of $K M$ (`injective_bebop2TerminalGain_mul_bebop2M`) and boundedness of `quadcopterInputSet`.
- **Amended formalization**: `SteadyStateMPC.tendsto_closedLoop_of_isOptimal` (`PaperLib/Optimization/Control/SteadyStateMPC/Stability.lean`) and `Papers.arxiv_2404_07267.bebop2MPC_closedLoop_stability` (`Papers/arxiv_2404_07267/QuadcopterMPC.lean`) establish $\theta^*(k) \to r$ via a local convex-combination perturbation $\theta_{\mathrm{cand}} = (1 - \varepsilon)\theta^*(k) + \varepsilon r$ inside the topological interior of $\Omega$.

## Source & Attribution

- **Title**: *Closed-Loop Model Identification and MPC-based Navigation of Quadcopters: A Case Study of Parrot Bebop 2*
- **Author(s)**: Mohsen Amiri, Mehdi Hosseinzadeh
- **Copyright**: Copyright © 2024 Mohsen Amiri, Mehdi Hosseinzadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07267 (`arXiv:2404.07267v1`); arXiv cs.RO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical and control-theoretic results of `arXiv:2404.07267v1` under standard Lean axioms (no extra axioms or `sorry`s):

- **Section 2 (Closed-Loop Model Identification)**:
  - Decoupled second-order translational quadcopter position dynamics `(1a)`–`(1c)` and continuous-time 6-state LTI state-space equivalence `(2a)`–`(2b)`.
  - Nominal PD position and yaw control laws `(3a)`–`(3d)` with Parrot Bebop 2 controller gains (Table 1) and closed-loop tracking-error ODEs.
  - Multi-sine identification reference trajectory `(4)` ($20\text{ s}$ periodicity and uniform amplitude bound) and convexity, compactness, closedness, and nonempty interior of the input constraint set $\mathcal{U} = \{u \in \mathbb{R}^3 \mid |u_x| \le 0.06,\, |u_y| \le 0.06,\, |u_z| \le 0.6\}$.
  - Identified Parrot Bebop 2 parameters (Table 2), analytical unforced velocity decay `(5)`, analytical step response `(6)` (restoring the input gain factor $\beta$), and single-axis SISO transfer function $G(s) = \beta / (s(s + \alpha))$ and Bode magnitude $|G(i\omega)| = |\beta| / (|\omega|\sqrt{\omega^2 + \alpha^2})$.
- **Section 3 (MPC-Based Navigation)**:
  - Exact Zero-Order Hold (ZOH) discretization `(7a)`–`(7b)` of the 6-state continuous-time model, Kalman controllability and observability for general ZOH parameters and for the identified Parrot Bebop 2 discrete-time matrices `(8a)`–`(8c)` at $T_s = 0.2\text{ s}$, and an entrywise $2 \times 10^{-5}$ error bound between the reported numerical state transition matrix $A_d$ and exact ZOH exponentiation.
  - Steady-state target parametrization $(M, L, W)$ in `(10)`, equilibrium existence and uniqueness, experimental tuning weights ($N = 10$, $Q_x = 5 I_6$, $Q_u = \mathrm{diag}(35, 20, 1)$, $Q_r = 500 I_3$, $Q_{fx} = I_6$), and unique stabilizing discrete-time algebraic Riccati equation (DARE) solution $Q_N \succ 0$ via Loewner monotone Riccati value iteration.
  - Closed-loop terminal observability of $(A_d + B_d K, K)$, constructive Gilbert–Tan finite determination of a positive horizon $\omega^\star > 0$ yielding a convex, closed, positively invariant terminal constraint set $\Omega = \Omega_{\omega^\star}$ in `(11)` with every equilibrium $(M\theta, \theta)$ in its topological interior.
  - One-step and infinite-horizon recursive feasibility (Theorem 3.1), existence of global minimizers, closed-loop asymptotic tracking stability $x(k) \to [r_1, 0, r_2, 0, r_3, 0]^\top$, $u(k) \to 0$, and $y(k) \to r$ (Theorem 3.2), and hover-to-target feasibility from the origin for arbitrary target positions $r \in \mathbb{R}^3$.
  - Piecewise-constant setpoint switching trajectories and the 3D lemniscate of Bernoulli trajectory at constant altitude $p_z^d(t) = 1.5\text{ m}$ (exact quartic algebraic equation, periodicity, spatial bounds, and $C^\infty$ regularity).
- **Physical Hardware Experiments**: Empirical flight tests on the physical Parrot Bebop 2 quadcopter with OptiTrack motion capture (Figures 3–7 and measured YALMIP solver timing statistics) are empirical laboratory measurements rather than mathematical theorems and are not part of the formal proof development.

## Module Mapping

| Source Section | Module | Key Declarations |
|---|---|---|
| Section 2.1, 2.2 (Model, PD Control, Responses) | `Papers/arxiv_2404_07267/QuadcopterModel.lean` | `QuadcopterParams`, `bebop2Params`, `stateMatrixAc`, `inputMatrixBc`, `outputMatrixCc`, `IsSecondOrderPositionTrajectory`, `IsStateSpaceTrajectory`, `pdPositionControl`, `identificationReference`, `quadcopterInputSet`, `freeVelocityPosition`, `stepInputPosition` |
| Section 2.2 (Bode), Section 3.1 (Discretization) | `Papers/arxiv_2404_07267/QuadcopterDiscretization.lean` | `quadcopterZOHStateMat`, `quadcopterZOHInputMat`, `zohStateMat_stateMatrixAc_eq`, `zohInputMat_inputMatrixBc_eq`, `isControllable_quadcopterZOH`, `isObservable_quadcopterZOH`, `bebop2Ad`, `bebop2Bd`, `bebop2Cd`, `isControllable_bebop2`, `isObservable_bebop2`, `bebop2Ad_approx_zoh`, `sisoTransferFun_axis_eq`, `norm_sisoTransferFun_axis_imag` |
| Sections 3.2–3.6 (Steady-State MPC, DARE, Stability) | `Papers/arxiv_2404_07267/QuadcopterMPC.lean` | `bebop2M`, `bebop2L`, `bebop2W`, `existsUnique_steadyState_bebop2`, `bebop2Horizon`, `bebop2Qx`, `bebop2Qu`, `bebop2Qr`, `bebop2Qfx`, `bebop2QN`, `isStabilizingDARE_bebop2QN`, `posDef_bebop2QN`, `bebop2OmegaStar`, `bebop2TerminalSet`, `bebop2MPCPlant`, `isWellPosed_bebop2MPCPlant`, `isPositiveInvariantSet_bebop2TerminalSet`, `bebop2MPC_recursive_feasibility`, `bebop2MPC_exists_closedLoopFeasibleSeq`, `bebop2MPC_exists_isOptimal`, `bebop2MPC_closedLoop_stability` |
| Sections 3.6–3.7 (Navigation Trajectories & Formalization notes) | `Papers/arxiv_2404_07267/QuadcopterNavigation.lean` | `isFeasible_bebop2MPCPlant_zero`, `bebop2MPC_exists_closedLoopOptimalSeq_of_hover`, `piecewiseConstantRef`, `bebop2ExperimentPiecewiseRef`, `lemniscateBernoulliRef`, `lemniscateBernoulliRef_quartic`, `bebop2LemniscateRef`, formalization notes counterexamples |
| Top-level export | `Papers/arxiv_2404_07267.lean` | Re-exports all four paper modules |

Reusable discrete-time steady-state-aware MPC theory (`SteadyStateMPC.TrackingPlant`, `SteadyStateMPC.terminalSet`, Gilbert–Tan finite determination `SteadyStateMPC.exists_pos_terminalSet_succ_eq`, recursive feasibility `SteadyStateMPC.isFeasible_shiftControl`, and asymptotic stability `SteadyStateMPC.tendsto_closedLoop_of_isOptimal`) is formalized in `PaperLib/Optimization/Control/SteadyStateMPC/`.
