# Numerical Discrete-Time Implementation of Continuous-Time Linear-Quadratic Model Predictive Control

Lean 4 formalization of Zhanhao Zhang, Anders Hilmar Damm Christensen, Steen Hørsholt, and John Bagterp Jørgensen, *"Numerical Discrete-Time Implementation of Continuous-Time Linear-Quadratic Model Predictive Control"* (`arXiv:2407.18825`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies between printed equations in `arXiv:2407.18825` (*Numerical Discrete-Time Implementation of Continuous-Time Linear-Quadratic Model Predictive Control*, by Zhanhao Zhang, Anders Hilmar Damm Christensen, Steen Hørsholt, and John Bagterp Jørgensen) and the underlying continuous-to-discrete linear-quadratic MPC derivations were identified during formalization, verified via compiling Lean 4 counterexamples, and repaired in the formalized theorems.

### 1. Omitted Sampling-Time Factor $T_s$ (and $\Phi_{21}$ Typo) in the Van Loan Matrix Exponential

- **Source location**: Section 2.1 (`NumericalMethods_ZHAZ.tex`, lines 109–113).
- **Note**: For the discrete-time process-noise covariance $R_{ww} = \int_0^{T_s} e^{A_c^s t} B_c^s (B_c^s)' (e^{A_c^s t})'\,dt$, the printed block matrix-exponential display writes
  $$\begin{bmatrix} \Phi_{11} & \Phi_{12} \\ 0 & \Phi_{21} \end{bmatrix} = \exp\left(\begin{bmatrix} -A_c^s & B_c^s {B_c^s}' \\ 0 & {A_c^s}' \end{bmatrix}\right), \qquad R_{ww} = \Phi_{22}' \Phi_{12},$$
  omitting the sampling period $T_s$ inside the matrix exponential (and printing $\Phi_{21}$ in the $(2,2)$ block while multiplying $\Phi_{22}' \Phi_{12}$). Without the factor $T_s$, the block product evaluates the integral on $[0, 1]$ rather than $[0, T_s]$.
- **Counterexample**: `Papers.arxiv_2407_18825.ns_vanLoan_missing_samplingTime_counterexample` (`Papers/arxiv_2407_18825/StochasticFilter.lean`) instantiates a controllable, observable, Schur-stable scalar system $A_c^s = -I_1$, $B_c^s = I_1$, $C_c^s = I_1$ at sampling time $T_s = 2 > 0$, showing $\Phi_{22}(1)^\top \Phi_{12}(1) \neq R_{ww}(A_c^s, B_c^s, 2)$.
- **Formalized statement**: `Papers.arxiv_2407_18825.ns_stochastic_discretization_vanLoan` establishes $R_{ww} = \Phi_{22}(T_s)^\top \Phi_{12}(T_s)$ from $\exp\bigl(T_s \begin{bmatrix} -A_c^s & B_c^s (B_c^s)^\top \\ 0 & (A_c^s)^\top \end{bmatrix}\bigr)$ for all $T_s \in \mathbb{R}$.

### 2. Transposed Noise Covariances $R_{ww}$ and $R_{vv}$ in the Stationary Kalman Filter and DARE

- **Source location**: Section 2.1, Eq. (12c) (Kalman filter coefficients) and Eq. (13) (stationary Kalman DARE).
- **Note**: With state process-noise covariance $R_{ww} \in M_{n_s}(\mathbb{R})$ and measurement-noise covariance $R_{vv} \in M_{n_z}(\mathbb{R})$ (Eq. (11)), the printed equations swap $R_{ww}$ and $R_{vv}$:
  $$R_e = C^s P^s ({C^s})' + R_{ww}, \qquad P^s = A^s P^s ({A^s})' - A^s P^s ({C^s})' R_e^{-1} C^s P^s ({A^s})' + R_{vv}.$$
  When $n_s \neq n_z$ the matrix additions are dimensionally incompatible, and when $n_s = n_z$ with $R_{ww} \neq R_{vv}$ the stationary covariance $P^s$ fails the printed Riccati equation.
- **Counterexample**: `Papers.arxiv_2407_18825.ns_swapped_kalman_cov_counterexample` (`Papers/arxiv_2407_18825/StochasticFilter.lean`) constructs a Schur-stable, observable scalar system $A^s = \frac{1}{2} I_1$, $C^s = I_1$, $R_{ww} = I_1 \succ 0$, $R_{vv} = 4 I_1 \succ 0$ together with a Gaussian realization, proving that the unique stationary stabilizing covariance $P^s = (\sqrt{5} - 1) I_1$ refutes both swapped expressions and achieves strictly lower posterior mean-squared error than the swapped Kalman gain.
- **Amended statements**: `Papers.arxiv_2407_18825.nsInnovCov` ($R_e = C^s P^s (C^s)^\top + R_{vv}$), `Papers.arxiv_2407_18825.IsStationaryKalmanDARE`, and `Papers.arxiv_2407_18825.existsUnique_isStationaryKalmanDARE`.

### 3. Upper Summation Index in the Condensed Control-to-State Matrix $\Gamma_k$

- **Source location**: Section 2.2, Eq. (21) (condensed state rollout $x_k = b_k + \Gamma_k u$).
- **Note**: The printed definition $\Gamma_k = \sum_{i=0}^k A^{k-1-i} B I_i$ sums up to $i = k$ rather than $i = k - 1$. At $i = k$ the exponent $k - 1 - k = -1$ is negative (and undefined when $A$ is singular), and at $k = 0$ the sum produces a nonzero term $A^{-1} B I_0$ rather than $\Gamma_0 = 0$ (which is required for $x_0 = b_0 + \Gamma_0 u$).
- **Counterexample**: `Papers.arxiv_2407_18825.rolloutInputMap_upper_limit_counterexample` (`Papers/arxiv_2407_18825/ObjectivesAndConstraints.lean`) verifies on $A = I_1, B = I_1, N = 2$ at $k = 0$ that summing over $i \le 0$ yields a nonzero matrix distinct from `rolloutInputMap 2 A B 0 = 0`.
- **Amended statements**: `Papers.arxiv_2407_18825.rolloutInputMap` ($\Gamma_k = \sum_{i < k} A^{k-1-i} B I_i$) and `Papers.arxiv_2407_18825.controlTrajectory_eq_rolloutFreeResponse_add_rolloutInputMap`.

### 4. Unparenthesized Summation in the Condensed Input ROM Gradient $g_{\tilde u}$

- **Source location**: Section 2.3, Eq. (31b) (condensed input ROM and economic QP gradient).
- **Note**: The printed equation $g_{\tilde u} = \sum_{k=0}^{N-1} -I_0' Q_{\Delta u} u_{-1} + I_k' q_{eco}$ omits parentheses around $\sum_{k=0}^{N-1} I_k' q_{eco}$. Placing $-I_0' Q_{\Delta u} u_{-1}$ inside the sum over $k = 0, \dots, N - 1$ multiplies the initial-step boundary term by $N$ rather than $1$.
- **Counterexample**: `Papers.arxiv_2407_18825.romEcoQPGradient_unparenthesized_sum_counterexample` (`Papers/arxiv_2407_18825/ObjectivesAndConstraints.lean`) verifies on $N = 2$, $Q_{\Delta u} = I_1$, $q_{eco} = 0$, $u_{-1} = 1$ that summing $-I_0^\top Q_{\Delta u} u_{-1}$ over $k \in \{0, 1\}$ differs from the true gradient $-I_0^\top Q_{\Delta u} u_{-1} + \sum_{k=0}^{N-1} I_k^\top q_{eco}$.
- **Amended statements**: `Papers.arxiv_2407_18825.romEcoQPGradient` and `Papers.arxiv_2407_18825.sum_romEcoStageCost_eq_qpObj`.

## Source & Attribution

- **Title**: *Numerical Discrete-Time Implementation of Continuous-Time Linear-Quadratic Model Predictive Control*
- **Author(s)**: Zhanhao Zhang, Anders Hilmar Damm Christensen, Steen Hørsholt, John Bagterp Jørgensen
- **Copyright**: Copyright © 2025 Zhanhao Zhang, Anders Hilmar Damm Christensen, Steen Hørsholt, John Bagterp Jørgensen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.18825 (`arXiv:2407.18825`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the complete continuous-to-discrete modeling, filtering, objective discretization, condensed quadratic program (QP) reformulation, and receding-horizon algorithm design of Sections 1 and 2 of `arXiv:2407.18825`, together with the analytical sampling-time scaling comparison and a concrete fractionally delayed SISO instantiation corresponding to Sections 3 and 4, all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Exact Zero-Order Hold (ZOH) LQ Discretization (Section 1)**: Continuous-time quadratic output tracking stage cost (`ctOutputStageCost`), quadratic weight factorization (`ctOutputStageCost_eq_quadForm`), positive semidefiniteness (`posSemidef_ctOutputSampledWeight`), and exact multi-step uniform-grid equivalence between the continuous-time integral objective and the coupled discrete-time LQ stage cost (`integral_ctOutputStageCost_zoh_eq_sum_sampledLQStageCost`).
- **Noise-Separation (NS) Deterministic Realization (Section 2.1)**: Proper delayed deterministic SISO/MIMO transfer functions (`properSisoNumerPoly`, `delayedSisoTransferFun`, `mimoDelayedTransferMat`), strictly proper delay-free stochastic transfer matrices (`mimoStochasticTransferMat`), Euclidean delay decomposition $\tau = m T_s + \theta$, shift-register ZOH state-space realization (`delayedZohStateMat`, `delayedZohInputMat`, `delayedZohOutputMat`, `delayedZohFeedthroughMat`) with exact trajectory and output matching (`delayedZohAugState_eq_controlTrajectory`, `delayedZohOutput_eq_sampled_output`), zero-remainder singularity (`not_isUnit_delayedZohStateMat_zero_rem`), and block-diagonal MIMO stacking (`stackedNSStateMat`, `controlTrajectory_stackedNS`, `stackedNS_output_eq_sum`).
- **Stochastic Discretization & Stationary NS Kalman Filtering (Section 2.1)**: $T_s$-scaled Van Loan matrix-exponential representation of the discrete process-noise covariance $R_{ww}$ (`ns_stochastic_discretization_vanLoan`), noise-separated innovation cancellation (`nsInnovation_cancel_deterministic`), stationary discrete-time algebraic Riccati equation (DARE) characterization and Kalman–LQR transpose duality (`IsStationaryKalmanDARE`, `existsUnique_isStationaryKalmanDARE`), multi-step open-loop stochastic output prediction (`nsCombinedOutputPred`), and compiling counterexamples to the unscaled Van Loan display and swapped $(R_{ww}, R_{vv})$ Kalman formulas.
- **Condensed QP Objectives & Soft Constraint Penalties (Sections 2.2–2.4)**: Joint output-input tracking discretization (`integral_trackingObj_zoh_eq_sum`), certainty-equivalence stochastic variance decomposition (`expected_quadError_ns_decomposition`), condensed state rollout $x_k = b_k + \Gamma_k u$ (`controlTrajectory_eq_rolloutFreeResponse_add_rolloutInputMap`), tracking QP matrices (`trackingQPHessian`, `trackingQPGradient`, `sum_trackingStageCost_eq_qpObj`), input rate-of-movement (ROM) and economic QP matrices (`romEcoQPHessian`, `romEcoQPGradient`, `sum_romEcoStageCost_eq_qpObj`, `posDef_romEcoQPHessian_of_posDef`), and soft output slack penalty (`softSlackQPHessian`, `softSlackQPGradient`, `sum_softSlackPenalty_eq_qpObj`).
- **Full CT-LMPC QP, Algorithms 1 & 2, and Sampling-Time Scaling (Section 2.5 & Sections 3–4)**: Combined CT-LMPC QP assembly (`ctlmpcQPHessian`, `ctlmpcQPGradient`, `ctlmpcConstraintMat`, `ctlmpcConstraintRhs`, `ctlmpcTotalObjective_eq_qpObj`, `isQPFeasible_ctlmpc_iff`), existence, uniqueness, and KKT optimality (`existsUnique_ctlmpcQP_minimizer`, `isQPPrimalOpt_ctlmpc_iff_exists_isQPKKT`), offline design Algorithm 1 (`designCTLMPCOffline`) and online implementation Algorithm 2 (`implementCTLMPCOnline`, `implementCTLMPCOnline_matches_ctlmpcQP`), analytical sampling-time scaling comparison against conventional DT-LMPC (`ctlmpc_vs_dtlmpc_samplingTime_scaling`), and a concrete delayed-SISO benchmark instantiation (`ctlmpc_siso_delayed_benchmark_instantiation`). The numerical time-series plots generated by closed-loop simulation scripts in Section 3 are not simulated.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2407_18825`:

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2407_18825.lean` | All | Root module re-exporting all formalization leaves |
| `Papers/arxiv_2407_18825/ContinuousModel.lean` | §1, §2.1 | Continuous-time output LQ discretization, delayed SISO/MIMO transfer functions, ZOH shift-register realization, and stacked MIMO NS deterministic model |
| `Papers/arxiv_2407_18825/StochasticFilter.lean` | §2.1 | $T_s$-scaled Van Loan covariance discretization, stationary NS Kalman filter, DARE existence/uniqueness, multi-step prediction, and counterexamples |
| `Papers/arxiv_2407_18825/ObjectivesAndConstraints.lean` | §2.2–§2.4 | Joint tracking discretization, certainty-equivalence expectation split, condensed state rollout, tracking/ROM/economic QP matrices, and soft output slack penalties |
| `Papers/arxiv_2407_18825/CTLMPCAlgorithm.lean` | §2.5, §3–§4 | Full CT-LMPC QP assembly, polyhedral feasibility, unique optimal solution and KKT conditions, Algorithms 1 & 2, DT-LMPC scaling comparison, and delayed SISO witness |

Supporting general foundations in `PaperLib`:
- `PaperLib.Optimization.SampledDataLQ.VanLoan`: Van Loan's $2n \times 2n$ block upper-triangular matrix exponential and sampled-data process-noise covariance Gramians.
- `PaperLib.Optimization.SampledDataLQ.Discretization`: Intra-sample ZOH output propagation, exact sampled-data LQ weights $Q(h)$ and $M(h)$, uniform-grid cost equivalence, and $h \to 0$ small-step asymptotics.
