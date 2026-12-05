# Controllability of Continuous Networks and a Kernel-Based Learning Approximation (`arXiv:2403.08690v1`)

## Source & Attribution

- **Title**: *Controllability of continuous networks and a kernel-based learning approximation*
- **Author(s)**: Michael Herty, Chiara Segala, Giuseppe Visconti
- **Copyright**: Copyright © 2024 Michael Herty, Chiara Segala, Giuseppe Visconti (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2403.08690> (`arXiv:2403.08690v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2403.08690v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalizable definitions, propositions, theorems, corollaries, and concrete low-dimensional witnesses across Sections 2, 3, and 4 of `arXiv:2403.08690v1` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), isolated inside `namespace Papers.arxiv_2403_08690.Dynamics`.

One statement discrepancy in Corollary 1 (`\label{corr1}` in `Sections/Control_problem.tex`) for multi-particle (`M ≥ 2`) networks with a shared bias control is documented with a compiling Lean counterexample and sharp repaired statements in [Formalization Notes](#formalization-notes), together with clarifications on Theorem 2, Definition 2, Proposition 2, Theorem 3, and Assumptions `(A1)`–`(A2)`.

## Refuted Key Results

- **Corollary 1** (`\label{corr1}`, `Sections/Control_problem.tex:57`, lines 57–81, `arXiv:2403.08690v1`): shared-bias Kronecker network controllability fails for `M ≥ 2`, `d ≥ 1` (`Papers.arxiv_2403_08690.Dynamics.twoDim_twoParticle_net_not_controllable_witness`, sharp characterization [`Papers.arxiv_2403_08690.Dynamics.isMicroControllable_net_iff`](Papers/arxiv_2403_08690/MicroHumControllability.lean)).

All downstream sections of `arXiv:2403.08690v1` and sharp repaired variants of Corollary 1 ([`Papers.arxiv_2403_08690.Dynamics.isMicroControllable_net_single`](Papers/arxiv_2403_08690/MicroHumControllability.lean), [`Papers.arxiv_2403_08690.Dynamics.net_sharedBias_reachable_iff`](Papers/arxiv_2403_08690/MicroHumControllability.lean), [`Papers.arxiv_2403_08690.Dynamics.isControllable_net_individualBias`](Papers/arxiv_2403_08690/MicroHumControllability.lean)) are formalized; zero downstream claims depend unconditionally on the refuted `M ≥ 2` shared-bias claim.

## Section-to-Module Map

| Source Section (`arXiv:2403.08690v1`) | Lean Module | Key Declarations (`Papers.arxiv_2403_08690.Dynamics`) |
| --- | --- | --- |
| Section 2.0–2.1 (`Preliminaries.tex`, lines 1–52): discrete ResNets, activations, neural ODEs, Assumption 1 | [`Preliminaries.lean`](Papers/arxiv_2403_08690/Preliminaries.lean) | `coordActivation`, `reluActivation`, `sigmoidActivation`, `tanhActivation`, `gcuActivation`, `resnetStep`, `resnetRollout`, `discreteResnetLoss`, `uniformResnetStep`, `neuralODEField`, `IsNeuralODESolOn`, `microTrainingLoss` |
| Section 2.2 (`Preliminaries.tex`, lines 54–81): mean-field loss, characteristic flow, `W₁` limit | [`MeanFieldLimit.lean`](Papers/arxiv_2403_08690/MeanFieldLimit.lean) | `meanFieldPotentialLoss`, `meanFieldLoss`, `neuralCharFlow`, `isContinuityEquation_map_neuralCharFlow`, `wassersteinEDist_one_map_neuralCharFlow_param_perturbation_le`, `wassersteinEDist_one_empiricalMeasure_neuralODESol_le`, `tendsto_wassersteinEDist_one_empiricalMeasure_neuralODESol`, `tendsto_wassersteinEDist_one_empiricalMeasure_neuralCharFlow_ae` |
| Section 3 (`Control_problem.tex`, lines 13–23): linear control systems (Def. 1) & variation of constants | [`MicroControllability.lean`](Papers/arxiv_2403_08690/MicroControllability.lean) | `IsLinearControlSolOn`, `IsMicroControllable`, `IsMicroControllableNet`, `microReachableSet`, `linFundMatrix`, `linFundMatrixInv`, `linearControlTrajectory`, `isLinearControlSolOn_linearControlTrajectory` |
| Section 3 (`Control_problem.tex`, lines 24–81): adjoint system (Prop. 1), HUM (Thm. 2), Kronecker network (Cor. 1) | [`MicroHumControllability.lean`](Papers/arxiv_2403_08690/MicroHumControllability.lean) | `IsAdjointSolOn`, `adjointTrajectory`, `inner_terminal_adjoint_eq_integral`, `humControl`, `humOperator`, `microReachableSet_eq_range_humOperator`, `isMicroControllable_iff_range_humOperator`, `netWeightMatrix`, `netBiasMatrix`, `net_sharedBias_reachable_iff`, `isMicroControllable_net_single`, `isMicroControllable_net_iff`, `isControllable_net_individualBias` |
| Section 3 (`Control_problem.tex`, lines 83–153): mean-field controllability (Def. 2), Prop. 2, HUM operator (Thm. 3) | [`MeanFieldControllability.lean`](Papers/arxiv_2403_08690/MeanFieldControllability.lean) | `IsMeanFieldControllableFor`, `IsMeanFieldControllable`, `not_isMeanFieldControllable_id_one`, `linearMeanFieldFlow`, `adjointMeanFieldFlow`, `linearMeanFieldFlow_lp_inner_eq`, `meanFieldHumOp`, `meanFieldZeroInitReachable_eq_range_humOp` |
| Section 3 (`Control_problem.tex`, lines 155–245): extended autonomous flow transport PDEs (Props. 3–4) | [`ExtendedMeanFieldFlow.lean`](Papers/arxiv_2403_08690/ExtendedMeanFieldFlow.lean) | `ExtendedState`, `extendedFlowField`, `extendedFlow`, `extendedEmpiricalMeasure`, `isContinuityEquation_extendedEmpiricalMeasure`, `isContinuityEquation_map_extendedFlow`, `exists_extendedFlow_transport_marginals` |
| Subsection 3.1 (`Control_problem.tex`, lines 246–323): static control formulas & Figure 1 | [`StaticControlExample.lean`](Papers/arxiv_2403_08690/StaticControlExample.lean) | `staticControlFlow`, `staticControlBias`, `staticControlFlow_power_nat`, `staticControlFlow_power_rpow`, `staticControlFlow_exp`, `figure1_staticControl_benchmark` |
| Section 4 (`Results.tex`, lines 1–181): RKHS (Defs. 3–5), Gaussian kernel, KRR, PGD, Subsections 4.1–4.2 | [`KernelLearning.lean`](Papers/arxiv_2403_08690/KernelLearning.lean) | `ParamSpace`, `kernelExpansion`, `kernel_rkhs_realization_tfae`, `gaussianKernel_rkhs_realization`, `kernelRegObjective`, `existsUnique_kernelReg_minimizer`, `existsUnique_kernelInterp_coeffs`, `existsUnique_kernelInterp_rkhs_minNorm`, `pgdStep`, `microBenchmark_concrete_witness`, `mesoBenchmark_concrete_witness` |
| Root export | [`../arxiv-2403.08690.lean`](Papers/arxiv_2403_08690/) | Re-exports all eight modules above |

Reusable results on strict positive definiteness and nonsingularity of length-scale Gaussian RBF Gram matrices on arbitrary real inner-product spaces are also provided in [`PaperLib/Analysis/PositiveDefinite/GaussianKernel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PositiveDefinite/GaussianKernel.lean).

## Formalization Notes

*(Environment numbers below follow the paper's `svmult.cls` configuration without `envcountsame`: `assumption` shares the `theorem` counter [Assumption 1, Theorem 2, Theorem 3], while `definition`, `proposition`, and `corollary` have independent counters [Definitions 1–5, Propositions 1–4, Corollary 1].)*

### 1. Shared-Bias Multi-Particle Controllability in Corollary 1

- **Source Location**: `Sections/Control_problem.tex:57` (lines 57–81), in `arXiv:2403.08690v1`.
- **Discrepancy**: Corollary 1 states that for any weight matrix $w \in L^\infty((0, T); \mathbb{R}^{d \times d})$, the Kronecker network system
  $$\dot{X}(t) = (I_{M \times M} \otimes w(t)) X(t) + (\mathbf{1}_{M \times 1} \otimes I_{d \times d}) b(t)$$
  on $\mathbb{R}^{Md}$ is controllable for every pair $(X^0, Y) \in \mathbb{R}^{Md} \times \mathbb{R}^{Md}$ using a single shared bias control $b \in L^\infty((0, T); \mathbb{R}^d)$. Because every particle $i \in \{1, \dots, M\}$ obeys $\dot{x}_i(t) = w(t) x_i(t) + b(t)$ with the same $w(t)$ and $b(t)$, variation of constants gives
  $$x_i(T) = \Phi_w(T) x_i^0 + z, \qquad z := \Phi_w(T) \int_{t_0}^T \Phi_w(s)^{-1} b(s)\,ds \in \mathbb{R}^d,$$
  where the shift $z$ is independent of the particle index $i$. Consequently, for $M \ge 2$ and $d \ge 1$, the pairwise differences $x_i(T) - x_k(T) = \Phi_w(T)(x_i^0 - x_k^0)$ are invariant under the choice of $b$, and general terminal targets $Y \in \mathbb{R}^{Md}$ cannot be reached. (Equivalently, in the adjoint observability criterion of Theorem 2, any terminal adjoint vector $\Lambda^T = (\lambda_1^T, \dots, \lambda_M^T)$ with $\sum_{i=1}^M \lambda_i^T = 0$ yields $B(t)^\top \Lambda(t) = \sum_{i=1}^M \lambda_i(t) = 0$ identically.)
- **Lean Counterexample**: For $M = 2$, $d = 2$, $[t_0, T] = [0, 1]$, and $w \equiv 0$, [`Papers.arxiv_2403_08690.Dynamics.twoDim_twoParticle_net_not_controllable_witness`](Papers/arxiv_2403_08690/MicroHumControllability.lean) proves
  $$\neg\,\mathrm{IsMicroControllableNet}\,(I_2 \otimes 0)\,(\mathbf{1}_{2 \times 1} \otimes I_2)\,0\,1.$$
- **Sharp Repaired Statements**:
  1. **Single-particle (`M = 1`) shared-bias controllability**: [`Papers.arxiv_2403_08690.Dynamics.isMicroControllable_net_single`](Papers/arxiv_2403_08690/MicroHumControllability.lean) and [`Papers.arxiv_2403_08690.Dynamics.exists_continuous_bias_steers_net_single`](Papers/arxiv_2403_08690/MicroHumControllability.lean) prove that for $M = 1$, $t_0 < T$, and every $w \in L^\infty((t_0, T); \mathbb{R}^{d \times d})$, the network is controllable via a continuous shared bias $b$.
  2. **Exact necessary and sufficient condition for general `M, d`**: [`Papers.arxiv_2403_08690.Dynamics.net_sharedBias_reachable_iff`](Papers/arxiv_2403_08690/MicroHumControllability.lean) characterizes the exact reachable set $\{Y \in \mathbb{R}^{Md} \mid \exists z \in \mathbb{R}^d,\ \forall i,\ Y_i = \Phi_w(T) X_{0,i} + z\}$, and [`Papers.arxiv_2403_08690.Dynamics.isMicroControllable_net_iff`](Papers/arxiv_2403_08690/MicroHumControllability.lean) proves that shared-bias controllability on $[t_0, T]$ ($t_0 < T$) holds if and only if $M \le 1 \lor d = 0$.
  3. **Multi-particle controllability with particle-dependent biases**: [`Papers.arxiv_2403_08690.Dynamics.isControllable_net_individualBias`](Papers/arxiv_2403_08690/MicroHumControllability.lean) proves that when each particle receives its own bias control $b_i \in L^\infty((t_0, T); \mathbb{R}^d)$ (corresponding to $B(t) = I_{Md}$), full controllability holds on $[t_0, T]$ for every $M, d \in \mathbb{N}$, $t_0 < T$, and $w \in L^\infty((t_0, T); \mathbb{R}^{d \times d})$.

### 2. Microscopic Reachable Set and Ambient Dimension in Theorem 2

- **Source Location**: `Sections/Control_problem.tex:23`, `Sections/Control_problem.tex:41` (lines 41–44), in `arXiv:2403.08690v1`.
- **Clarification**: Line 23 writes $\mathcal{R} \subset \mathbb{R}^d$ before clarifying $y \in \mathbb{R}^{Md}$; the formalization uses state space $\mathbb{R}^{Md}$ in [`Dynamics.microReachableSet`](Papers/arxiv_2403_08690/MicroControllability.lean). Furthermore, Theorem 2 conflates the identity $\mathcal{R} = \Gamma(\mathbb{R}^{Md})$ (which always holds for the HUM operator $\Gamma$) with controllability ($\mathcal{R} = \mathbb{R}^{Md}$). The formalization cleanly separates the unconditional range identity [`Dynamics.microReachableSet_eq_range_humOperator`](Papers/arxiv_2403_08690/MicroHumControllability.lean) from the controllability equivalences [`Dynamics.isMicroControllable_iff_range_humOperator`](Papers/arxiv_2403_08690/MicroHumControllability.lean) and [`Dynamics.isMicroControllable_iff_adjoint_observability`](Papers/arxiv_2403_08690/MicroHumControllability.lean).

### 3. Linear-Activation Mean-Field Controllability (Definition 2)

- **Source Location**: `Sections/Control_problem.tex:87` (lines 83–91), in `arXiv:2403.08690v1`.
- **Clarification**: The prose preceding Definition 2 anticipates controllability under the identity activation $\sigma(x) = x$. However, for time-only Lipschitz controls $(w, b)$, the deterministic characteristic pushforward $(\Phi_T)_\# \mu_0$ cannot split a Dirac distribution $\delta_0$ into a two-point mixture $\frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$. [`Papers.arxiv_2403_08690.Dynamics.not_isMeanFieldControllable_id_one`](Papers/arxiv_2403_08690/MeanFieldControllability.lean) proves unconditionally that universal controllability in the sense of Definition 2 fails for $\sigma = \mathrm{id}$ in dimension $d = 1$ (while [`Dynamics.isMeanFieldControllableFor_id_dirac`](Papers/arxiv_2403_08690/MeanFieldControllability.lean) proves Dirac-to-Dirac steering).

### 4. Mean-Field Duality and HUM Operator in Proposition 2 and Theorem 3

- **Source Location**: `Sections/Control_problem.tex:116`, `Sections/Control_problem.tex:149` (lines 116–151), in `arXiv:2403.08690v1`.
- **Clarification**:
  1. **Proposition 2 (`\label{prop:flow}`, `Sections/Control_problem.tex:116`, lines 116–133)**: The displayed duality identity omits the initial-condition boundary term $\langle x_0(x), \Lambda(t_0; \lambda^T(x))\rangle$ arising from $\Phi(t_0, x) = x$, and assumes $\Phi(t, \cdot), \Lambda(t, \cdot) \in L^2(\mathbb{R}^d)$ with respect to Lebesgue measure (where neither $x \mapsto x$ nor nonzero constant $b(t)$ is Lebesgue $L^2$-integrable). [`Dynamics.linearMeanFieldFlow_lp_inner_eq`](Papers/arxiv_2403_08690/MeanFieldControllability.lean) restores the boundary term over any finite measure $\mu_0$ on $\mathbb{R}^d$, and [`Dynamics.zeroInitLinearMeanFieldFlow_lp_inner_eq`](Papers/arxiv_2403_08690/MeanFieldControllability.lean) records the zero-initial-state specialization.
  2. **Theorem 3 (`\label{thm:flow}`, `Sections/Control_problem.tex:149`, lines 135–151)**: The statement writes $\mathcal{R}_\Phi = \Gamma_\Phi(\mathbb{R}^d)$ while conflating spatially uniform time-only controls $b(t)$ with the spatially varying feedback $\bar{b}(t, x) = \Lambda(t, x)$ of `\eqref{eq:control_flow}`. For time-only controls $b \in L^\infty((t_0, T); \mathbb{R}^d)$ and zero initial state, [`Dynamics.meanFieldHumControl`](Papers/arxiv_2403_08690/MeanFieldControllability.lean) averages the adjoint over $\mu_0$ via $b(s) = \int_{\mathbb{R}^d} \Lambda(s; \lambda^T(x))\,d\mu_0(x)$, and [`Dynamics.meanFieldZeroInitReachable_eq_range_humOp`](Papers/arxiv_2403_08690/MeanFieldControllability.lean) together with [`Dynamics.range_meanFieldHumOp_eq_const`](Papers/arxiv_2403_08690/MeanFieldControllability.lean) prove that for any probability measure $\mu_0$ and $t_0 < T$, $\mathcal{R}_\Phi = \Gamma_\Phi(L^2(\mu_0))$ coincides with the spatially constant fields $x \mapsto z$. Pointwise $(x, y)$-dependent bias controls $b(t, x, y)$ are handled rigorously via the extended autonomous flow in [`ExtendedMeanFieldFlow.lean`](Papers/arxiv_2403_08690/ExtendedMeanFieldFlow.lean).

### 5. Mean-Field Assumptions `(A1)`–`(A2)` and Textbook RKHS Definitions

- **Assumptions `(A1)`–`(A2)` (`Sections/Preliminaries.tex:63`, lines 63–67)**: Scalar activations $\sigma : \mathbb{R} \to \mathbb{R}$ lift componentwise via `Dynamics.coordActivation σ`, and characteristic flow well-posedness and $W_1$ stability ([`MeanFieldLimit.lean`](Papers/arxiv_2403_08690/MeanFieldLimit.lean)) hold under scalar Lipschitz continuity of $\sigma$ and continuity of $(w, b)$ on $[0, T]$, without requiring boundedness `(A2)` or Lipschitz time regularity.
- **Textbook RKHS Definitions 3–5 (`Sections/Results.tex:25`, lines 25–39)**: Feature-map kernels, reproducing property, and continuous evaluation functionals are formalized using `PaperLib`'s `RKHS` typeclass in [`Dynamics.kernel_rkhs_realization_tfae`](Papers/arxiv_2403_08690/KernelLearning.lean) and [`Dynamics.gaussianKernel_rkhs_realization`](Papers/arxiv_2403_08690/KernelLearning.lean).
