# Efficient Model Predictive Control for Nonlinear Systems Modelled by Deep Neural Networks

Lean 4 formalization of:

- Jianglin Lan, *"Efficient model predictive control for nonlinear systems modelled by deep neural networks"*, `arXiv:2405.10372v1` (2024), https://arxiv.org/abs/2405.10372.

## Scope

All compiled mathematical definitions, system models, optimization formulations, propositions, and benchmark constructions in `arXiv:2405.10372v1` (Sections 1–6: `sections/abstract.tex`, `sections/introduction.tex`, `sections/preliminary.tex`, `sections/tracking.tex`, `sections/method.tex`, `sections/simulation.tex`, and `sections/conclusion.tex`) are formalized inside `namespace Papers.arxiv_2405_10372` and verified completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Uncompiled draft fragments (`sections/appendix.tex` and `sections/application.tex`) are not `\input`-included by `main.tex` and are excluded from the compiled formalization scope.

## Module Structure & Main Declarations

- [`Papers/arxiv-2405.10372.lean`](Papers/arxiv_2405_10372/) (`Papers.arxiv_2405_10372`): root module re-exporting all submodules.
- [`Papers/arxiv-2405.10372/System.lean`](Papers/arxiv_2405_10372/System.lean) (`Papers.arxiv_2405_10372.System`):
  - `NNDynamicSystem`: discrete-time affine-plus-neural-network dynamics `x(t+1) = A x(t) + B u(t) + D f_nn(x(t), u(t))` and output `y(t) = C x(t)` (Section 2, system dynamics and feedforward ReLU neural network equations) on canonical `PaperLib.NumericalAnalysis.NeuralNetwork.Defs` carriers (`ANN`, `ANNChain`, `AffineLayer`), with box state and input constraints `𝒳` and `𝒰` (Section 2, box constraint definitions).
  - `affineLayerIABounds`, `chainIAOutputBounds`, `chainPreActBounds`, `NNDynamicSystem.iaOutputBounds`, `NNDynamicSystem.iaPreActBounds`: recursive interval arithmetic propagation (Section 2, interval arithmetic bound equations, repaired to retain layer bias terms `+ bᵢ`; see `## Formalization Notes`).
  - `affineLayerIABounds_sound`, `chainIAOutputBounds_sound`, `chainPreActBounds_sound`, `NNDynamicSystem.iaOutputBounds_sound`, `NNDynamicSystem.iaPreActBounds_sound`: soundness theorems proving interval containment of all pre-activations and neural-network outputs.
- [`Papers/arxiv-2405.10372/TrackingMPC.lean`](Papers/arxiv_2405_10372/TrackingMPC.lean) (`Papers.arxiv_2405_10372.TrackingMPC`):
  - `NNDynamicSystem.IsSteadyState`, `NNDynamicSystem.steadyStateEq_iff_blockMatrix`, `NNDynamicSystem.IsOptimalSteadyState`: steady-state target equations and target optimization problem (Section 3, steady-state target design).
  - `dualModeControl`, `terminalControl`, `NNDynamicSystem.nnError`, `NNDynamicSystem.trackingError_step`, `NNDynamicSystem.dualMode_trackingError_step`: dual-mode feedback parameterization `u(t) = K(x(t) - x^*) + u^* + c(t)` and tracking error dynamics (Section 3, dual-mode controller and error system equations).
  - `polyhedralSet`, `terminalSet`, `NNDynamicSystem.nnErrorDisturbanceSet`, `NNDynamicSystem.terminalSet_isPositiveInvariant`: robust positive invariance of the terminal set `𝒳_f` (Section 3, terminal constraint set).
  - `dare_terminal_lyapunov_identity`: discrete-time algebraic Riccati Lyapunov decrease identity (`Matrix.riccatiStep`, `Matrix.lqrGain`).
  - `chainRelTrace`, `chainRelTrace_exact_iff`, `mpcCost`, `NNDynamicSystem.IsOriginMPCFeasible`, `NNDynamicSystem.IsOriginMPCOptimal`: original nonlinear neural-network tracking MPC problem (Section 3, original MPC formulation).
- [`Papers/arxiv-2405.10372/RelaxationsAndComparison.lean`](Papers/arxiv_2405_10372/RelaxationsAndComparison.lean) (`Papers.arxiv_2405_10372.RelaxationsAndComparison`):
  - `IsMIPNeuronFeasible`, `mipNeuron_iff_caseSplit`, `exists_mipNeuron_iff_relu`, `chainMIPTrace`, `chainMIPTrace_iff_exact`: binary big-M mixed-integer linear reformulation of ReLU units (Section 4.1, binary indicator split and MIP ReLU constraints).
  - `NNDynamicSystem.IsMIPMPCFeasible`, `NNDynamicSystem.IsMIPMPCOptimal`, `NNDynamicSystem.mipMPC_feasible_iff_originMPC_feasible`, `NNDynamicSystem.mipMPC_optimal_iff_originMPC_optimal`: exact feasibility and global optimality equivalence between the original nonlinear MPC problem (Section 3) and the MIP MPC problem (Section 4.1, `sections/method.tex`, lines 21–32).
  - `triangleSlope`, `IsLRNeuronFeasible`, `relu_mem_lrNeuron`, `mipNeuron_imp_lrNeuron`, `chainLRTrace`, `NNDynamicSystem.IsLRMPCFeasible`, `NNDynamicSystem.IsLRMPCOptimal`: triangle linear relaxation (Section 4.2, triangle ReLU over-approximation and LR MPC problem).
  - `NNDynamicSystem.enhancedMPCCost`, `NNDynamicSystem.IsEnhancedLRMPCOptimal`, `NNDynamicSystem.zero_enhancedMPCCost_imp_steadyState`: enhanced linear relaxation (Section 4.3, enhanced cost function and eLR MPC problem) with neural-network output regularization `‖f_nn(k|t) - f_nn(x^*, u^*)‖_Φ²`.
  - `NNDynamicSystem.originMPC_feasible_imp_lrMPC_feasible`, `NNDynamicSystem.lrMPC_cost_le_mipMPC_cost`, `NNDynamicSystem.lrMPC_cost_le_eLRMPC_cost`, `NNDynamicSystem.mip_dominates_true_feasible_policy`, `NNDynamicSystem.elr_dominates_lr_under_gap_bound`: **Proposition 4.1** (Section 4.4, `sections/method.tex`, lines 89–92), decomposing the surrogate objective and closed-loop tracking cost comparison among MILP, LR, and eLR MPC.
  - `inactive_neuron_fixed_zero`, `active_neuron_fixed_id`: bound-tightening neuron pruning rules for stable inactive (`û_{i,j} ≤ 0`) and active (`l̂_{i,j} ≥ 0`) neurons (`sections/method.tex`, lines 96–98).
- [`Papers/arxiv-2405.10372/InvertedPendulum.lean`](Papers/arxiv_2405_10372/InvertedPendulum.lean) (`Papers.arxiv_2405_10372.InvertedPendulum`):
  - `pendulumDirectStep`, `pendulumA`, `pendulumB`, `pendulumD`, `pendulumC`, `pendulumNonlinearity`, `pendulum_reformulation_eq`, `pendulum_controllable`: Section 5 discrete-time inverted pendulum model (direct dynamics and affine-plus-nonlinearity reformulation) and controllability proof.
  - `pendulum_weights_posDef`: positive definiteness of simulation weights `Q`, `R`, `R_s`, and `Φ`.
  - `exists_pendulum_mpc_feasible`: joint intended-domain non-vacuity witness on a 3-layer ReLU pendulum model over horizon `N = 2`.
  - `iaBounds_omitted_bias_counterexample`: compiling counterexample illustrating the omitted bias term in the Section 2 interval arithmetic bounds (see `## Formalization Notes`).

## Formalization Notes

The notes below record minor notational and structural discrepancies between the compiled LaTeX source of Jianglin Lan, *"Efficient model predictive control for nonlinear systems modelled by deep neural networks"*, `arXiv:2405.10372v1` (2024), and the Lean 4 formalization in `Papers/arxiv-2405.10372/`.

### 1. Omitted Bias Terms in Interval Arithmetic Bounds (`sections/preliminary.tex`, Section 2 interval arithmetic bounds, lines 35–42)

- **Source statement (`arXiv:2405.10372v1`, `sections/preliminary.tex`, lines 37–41)**: The interval arithmetic bound equations in Section 2 write the layer-wise interval propagation for the neural network (`zᵢ = φ(ẑᵢ)`, `ẑᵢ = Wᵢ zᵢ₋₁ + bᵢ` for `i ∈ [1, L - 1]`, and `f_nn(z₀) = W_L z_{L-1} + b_L`) as
  $$\hat{l}_i = W_i^{+} l_{i-1} + W_i^{-} u_{i-1}, \qquad \hat{u}_i = W_i^{-} l_{i-1} + W_i^{+} u_{i-1}, \qquad i \in [1, L-1],$$
  $$\underline{f}_\text{nn} = W_L^{+} l_{L-1} + W_L^{-} u_{L-1}, \qquad \overline{f}_\text{nn} = W_L^{-} l_{L-1} + W_L^{+} u_{L-1},$$
  omitting the additive layer bias vectors `bᵢ` (`i ∈ [1, L - 1]`) and `b_L` from all bounds.
- **Discrepancy and counterexample**: When `bᵢ ≠ 0`, the true pre-activation `ẑᵢ = Wᵢ zᵢ₋₁ + bᵢ` need not lie in `[Wᵢ⁺ lᵢ₋₁ + Wᵢ⁻ uᵢ₋₁, Wᵢ⁻ lᵢ₋₁ + Wᵢ⁺ uᵢ₋₁]`. For example, for a single-layer affine map `y = 0 · v + 1` on `[0, 0]`, the bias-omitted interval is `[0, 0]`, which excludes `y = 1` (formalized in [`iaBounds_omitted_bias_counterexample`](Papers/arxiv_2405_10372/InvertedPendulum.lean)).
- **Formalization repair**: [`affineLayerIABounds`](Papers/arxiv_2405_10372/System.lean) retains `+ L.bias` in both the lower and upper bounds (`W⁺ l + W⁻ u + b` and `W⁻ l + W⁺ u + b`), under which [`affineLayerIABounds_sound`](Papers/arxiv_2405_10372/System.lean), [`chainIAOutputBounds_sound`](Papers/arxiv_2405_10372/System.lean), and [`chainPreActBounds_sound`](Papers/arxiv_2405_10372/System.lean) hold unconditionally.

### 2. Omitted Affine Pre-Activation and Output Layer Formula in Original MPC (`sections/tracking.tex`, Section 3 original MPC constraints, lines 113–115)

- **Source statement (`arXiv:2405.10372v1`, `sections/tracking.tex`, lines 113–115)**: In the original MPC problem (Section 3), the hidden-layer activation constraint (line 113) writes
  $$z_i(k) = \phi(\hat{z}_i(k)), \quad i \in [1, L-1],$$
  omitting the pre-activation affine relation `ẑᵢ(k) = Wᵢ zᵢ₋₁(k) + bᵢ` from the neural network definition (`sections/preliminary.tex`, line 17), and the output-layer constraint (line 115) prints
  $$f_\text{nn}(k|t) = \hat{z}_{L-1}(k)$$
  instead of the output affine layer equation `f_nn(k|t) = W_L z_{L-1}(k) + b_L` (`sections/preliminary.tex`, line 18).
- **Formalization repair**: [`chainRelTrace`](Papers/arxiv_2405_10372/TrackingMPC.lean) enforces both `ẑᵢ = Wᵢ zᵢ₋₁ + bᵢ` and `zᵢ = multidimAct relu ẑᵢ` inductively across every hidden layer `i ∈ [1, L - 1]` and applies the output affine layer `W_L z_{L-1} + b_L` at the final layer, matching the neural network definition in Section 2 and the MIP MPC formulation in Section 4.1.

### 3. Prediction Horizon Index Range on Relaxation Constraints (`sections/method.tex`, Section 4.2 LR and Section 4.3 eLR neuron constraints, lines 59 and 82)

- **Source statement (`arXiv:2405.10372v1`, `sections/method.tex`, lines 59 and 82)**: The LR and eLR neuron relaxation constraints (lines 59 and 82) index over `k ∈ [1, N - 1]`, whereas the MIP MPC formulation (`sections/method.tex`, line 30) indexes over `k ∈ [1, N]` and `f_nn(k|t)` enters the state dynamics across all `N` prediction steps (`k ∈ [1, N]`).
- **Formalization repair**: Using 0-based indexing `k ∈ {0, ..., N - 1}` uniformly across [`IsOriginMPCFeasible`](Papers/arxiv_2405_10372/TrackingMPC.lean), [`IsMIPMPCFeasible`](Papers/arxiv_2405_10372/RelaxationsAndComparison.lean), and [`IsLRMPCFeasible`](Papers/arxiv_2405_10372/RelaxationsAndComparison.lean), every predicted step `x(k+1)` is constrained by the neural network at step `k`.

### 4. Solution Quality Ordering in Proposition 4.1 (`sections/method.tex`, Section 4.4, lines 88–92)

- **Source statement (`arXiv:2405.10372v1`, `sections/method.tex`, lines 88–92)**: Proposition 4.1 states:
  > *"The solution quality of the proposed methods satisfy: $S_\text{LR} \leq S_\text{eLR} \leq S_\text{MIP} = S_\text{origin}$."*
  Line 88 introduces $S_\text{method}$ informally as *"the solution quality (optimality or tracking accuracy) $S_\text{method}$"* without a mathematical formula.
- **Formalization clarification**:
  - **Open-loop optimization objective (`mpcCost` / `enhancedMPCCost`)**: Because the triangle relaxation enlarges the feasible set and `\|f_\text{nn}(k|t) - f_\text{nn}(x^*, u^*)\|_\Phi^2 \geq 0`, the optimal open-loop surrogate objectives satisfy `J^*_\text{LR} \leq J^*_\text{eLR}` ([`lrMPC_cost_le_eLRMPC_cost`](Papers/arxiv_2405_10372/RelaxationsAndComparison.lean)) and `J^*_\text{LR} \leq J^*_\text{MIP}` ([`lrMPC_cost_le_mipMPC_cost`](Papers/arxiv_2405_10372/RelaxationsAndComparison.lean)), whereas `J^*_\text{eLR}` and `J^*_\text{MIP}` are not ordered without bounding the regularization weight `Φ`.
  - **Closed-loop tracking accuracy (`trueMPCObjective`)**: When higher solution quality corresponds to lower trajectory cost evaluated on the true nonlinear dynamics (`trueMPCObjective`), MILP is equivalent to the original MPC ([`mipMPC_optimal_iff_originMPC_optimal`](Papers/arxiv_2405_10372/RelaxationsAndComparison.lean)) and achieves the global minimum among true-feasible policies ([`mip_dominates_true_feasible_policy`](Papers/arxiv_2405_10372/RelaxationsAndComparison.lean)), while eLR improves upon LR (`S_\text{LR} \leq S_\text{eLR}`, i.e., lower closed-loop tracking cost for eLR than LR) under an explicit gap-control condition ensuring that the neural-network output penalty suppresses the approximation discrepancy ([`elr_dominates_lr_under_gap_bound`](Papers/arxiv_2405_10372/RelaxationsAndComparison.lean)).

## Source & Attribution

- **Title**: Efficient model predictive control for nonlinear systems modelled by deep neural networks
- **Creator**: Jianglin Lan
- **arXiv identifier**: `arXiv:2405.10372v1` (https://arxiv.org/abs/2405.10372)
- **Original copyright**: Copyright (c) 2024 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code at https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty disclaimer**: Provided without warranties as set forth in the CC BY 4.0 license (Section 5 of the legal code).
- **Adaptation notice**: Mathematical definitions, statements, and proofs have been translated and formalized in Lean 4 (AI-generated formalization); no endorsement by the original author is implied.
