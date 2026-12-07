# Achievable Rate Optimization for Stacked Intelligent Metasurface-Assisted Holographic MIMO Communications

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, gradient analysis, block projections, smoothness bounds, convergence guarantees, and computational complexity from:

- **Title**: *Achievable Rate Optimization for Stacked Intelligent Metasurface-Assisted Holographic MIMO Communications*
- **Authors**: Anastasios Papazafeiropoulos, Jiancheng An, Pandelis Kourtessis, Tharmalingam Ratnarajah, Symeon Chatzinotas
- **Source**: `arXiv:2402.16415v2` (`cs.IT`, February 2024), <https://arxiv.org/abs/2402.16415>

## Scope

All definitions, propositions, theorems, and counterexamples in `Papers.arxiv_2402_16415` (together with their reusable matrix-calculus and optimization prerequisites in `PaperLib`) are formalized and proved in Lean 4. Where the source preprint contains mathematical slips in intermediate formulas or hypotheses, this formalization both proves the sharp repaired statements and commits compiling counterexamples on genuine system configurations; see [Formalization Notes](#formalization-notes) for details. Numerical simulation plots in Section V (Monte Carlo rate curves vs. SNR, layer count, and meta-atom count) are empirical performance illustrations rather than mathematical theorems and are outside the scope of theorem formalization.

## Module Map

| Module | Source Correspondence | Main Declarations |
| :--- | :--- | :--- |
| [`SystemModel.lean`](Papers/arxiv_2402_16415/SystemModel.lean) | Section II, eqs. `(1)`–`(20)`, Problem `(P)` | `SimConfig`, `SimConfig.WellPosed`, `txAtomX`, `txAtomZ`, `rxAtomX`, `rxAtomZ`, `txIntraDist`, `rxIntraDist`, `txLayerDist`, `rxLayerDist`, `txFirstLayerDist`, `rxFirstLayerDist`, `rayleighSommerfeldCoeff`, `txSimMat`, `rxSimMat`, `txCorrMat`, `rxCorrMat`, `hmimoChannel`, `endToEndChannel`, `normalizedChannel`, `gramKernel`, `objFn`, `achievableRate`, `objFnState`, `achievableRateState`, `covFeasibleSet`, `txPhaseSet`, `rxPhaseSet`, `simFeasibleSet`, `unitSimConfig`, `twoByTwoSimConfig` |
| [`Gradients.lean`](Papers/arxiv_2402_16415/Gradients.lean) | Section III.B (Lemma 1), Appendix A | `normalizedHMIMO`, `txGradMat`, `rxGradMat`, `covGrad`, `txWirtingerGrad`, `rxWirtingerGrad`, `gradTx`, `gradRx`, `gradState`, `hasFDerivAt_txSimMat`, `hasFDerivAt_rxSimMat`, `hasFDerivAt_objFnState`, `hasGradientAt_objFnState`, `hasFDerivAt_achievableRateState`, `hasGradientAt_achievableRateState` |
| [`Projections.lean`](Papers/arxiv_2402_16415/Projections.lean) | Section III.A, III.C, Algorithm 1, Appendix A | `paperRxCkOne`, `erratum_rxGrad_paperRxCkOne_counterexample`, `covProj`, `txPhaseProj`, `rxPhaseProj`, `algoOneStep`, `IsAlgoOneSeq`, `isAlgoOneSeq_iff_isThreeBlockProjAscent` |
| [`ChannelBounds.lean`](Papers/arxiv_2402_16415/ChannelBounds.lean) | Section IV.A (Definition 1 of $\Lambda$-smoothness; Proposition 1, part 1) | `txPolydiskSet`, `rxPolydiskSet`, `polydiskFeasibleSet`, `txSimBound`, `rxSimBound`, `txSimLipschitz`, `rxSimLipschitz`, `normalizedChannelBound`, `covGradLipQ`, `covGradLipTx`, `covGradLipRx`, `norm_covGrad_sub_le` |
| [`Smoothness.lean`](Papers/arxiv_2402_16415/Smoothness.lean) | Section IV.A (Proposition 1, Theorem 1), Appendices B–C | `txMidBound`, `rxMidBound`, `gradTxLipQ`, `gradTxLipTx`, `gradTxLipRx`, `gradRxLipQ`, `gradRxLipTx`, `gradRxLipRx`, `norm_gradTx_sub_le`, `norm_gradRx_sub_le`, `smoothnessConst`, `isSmoothOn_objFnState_polydisk`, `isSmoothOn_objFnState`, `isSmoothOn_achievableRateState`, `paperProp1CovGradRhs`, `erratum_prop1_covGrad_rhs_counterexample`, `paperThm1Lambda`, `erratum_thm1_paperLambda_counterexample` |
| [`Convergence.lean`](Papers/arxiv_2402_16415/Convergence.lean) | Section IV.A (Theorem 2, Armijo–Goldstein line search), Section IV.B (complexity), Appendix D | `IsCriticalPoint`, `isCriticalPoint_of_proxFixed`, `algoOne_convergence_and_criticality`, `algoOne_achievableRate_convergence`, `exists_armijo_backtrack_algoOne`, `exists_armijo_backtrack_achievableRate`, `paperAlgoOneComplexity`, `paperAlgoOneComplexity_eq_expanded`, `paperAlgoOneComplexity_le_cubic`, `erratum_thm2_vanishing_stepsize_counterexample`, `erratum_appD_torus_convex_vi_counterexample`, `twoByTwo_joint_nonvacuity_witness` |

## Reusable Library Extensions

The formalization also contributes three general-purpose mathematical modules in `PaperLib`:

- `PaperLib.Analysis.Matrix.ComplexLogDetExt`: Matrix Fréchet differentiability of `X ↦ log (det (I + X)).re` on complex matrices (`Matrix.hasFDerivAt_re_log_det_one_add_hermFrobenius`, `Matrix.hasFDerivAt_re_log_det_one_add_bilin`, `Matrix.hasFDerivAt_re_log_det_one_add_diagonal`) and resolvent norm bounds.
- `PaperLib.Optimization.Conic.TraceCapProjection`: Spectral-cap metric projection onto the positive semidefinite trace-ball cone `{Q ⪰ 0 | Tr(Q) ≤ P}` (`Optimization.traceBallProj_eq_metricProj`).
- `PaperLib.Optimization.FirstOrder.ProjectedAscent`: Smooth three-block projected gradient ascent with blockwise step-size bounds, Armijo–Goldstein backtracking termination, and unit-modulus torus stationarity (`Optimization.threeBlockProjAscent_convergence`, `Optimization.exists_armijo_backtrack_threeBlock`).

## Source & Attribution

- **Title**: *Achievable Rate Optimization for Stacked Intelligent Metasurface-Assisted Holographic MIMO Communications*
- **Creators / Authors**: Anastasios Papazafeiropoulos, Jiancheng An, Pandelis Kourtessis, Tharmalingam Ratnarajah, Symeon Chatzinotas
- **Copyright Notice**: Copyright © 2024 the author(s).
- **Canonical Preprint Record**: `arXiv:2402.16415v2`, <https://arxiv.org/abs/2402.16415>
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical deed <https://creativecommons.org/licenses/by/4.0/>, full legal code <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind (see `CC BY 4.0` Section 5 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation / Modification Notice**: This directory contains an adapted work consisting of an AI-generated Lean 4 formalization and accompanying documentation translated and adapted from `arXiv:2402.16415v2`.
- **Non-Endorsement Notice**: No endorsement of this formalization or its modifications by the original authors or licensors is implied.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source (`StackedMIMOCapacity.tex`, `arXiv:2402.16415v2`) during formalization, together with the compiling Lean 4 counterexamples and repaired statements in `Papers.arxiv_2402_16415`.

### 1. Receive SIM Phase Gradient Formula (`C_k`) in Section III.B and Appendix A

- **Source location**: `StackedMIMOCapacity.tex`, Section III.B (Lemma 1) and Appendix A (proof of Lemma 1).
- **Issue**: The paper defines the receive phase-gradient matrix for layer $k$ as
  $$\mathrm{C}_k = \mathbf{U}^k \mathbf{K} \bar{\mathbf{H}} \mathbf{Q} \mathbf{P}^{\mathrm{H}} \bar{\mathbf{G}}^{\mathrm{H}}$$
  and writes the gradient with respect to $\boldsymbol{\psi}_k$ via $\mathrm{diag}(\mathrm{C}_k^{\mathrm{H}})$. First, $\mathbf{U}^k \in \mathbb{C}^{N \times N}$ has $N$ columns while $\mathbf{K} = (\mathbf{I}_{N_r} + \bar{\mathbf{H}} \mathbf{Q} \bar{\mathbf{H}}^{\mathrm{H}})^{-1} \in \mathbb{C}^{N_r \times N_r}$ has $N_r$ rows, so the matrix product $\mathbf{U}^k \mathbf{K}$ is only conformable when $N = N_r$. Second, even when $N = N_r = 1$ and $L = K = 1$, differentiating $\log \det(\mathbf{I}_{N_r} + \bar{\mathbf{H}} \mathbf{Q} \bar{\mathbf{H}}^{\mathrm{H}})$ with respect to $\boldsymbol{\psi}_k$ in $\mathbf{U} = \mathbf{U}_1 \boldsymbol{\Psi}_1 \cdots \boldsymbol{\Psi}_K \mathbf{U}_K$ places the input-to-layer prefix $\mathbf{U}_{\text{pre},k}$ on the right of $\boldsymbol{\Psi}_k$ and the layer-to-antenna suffix $\mathbf{U}_{\text{suf},k}$ on the left of $\boldsymbol{\Psi}_k$, with $\mathbf{K}$ sitting between $\mathbf{U}_{\text{suf},k}^{\mathrm{H}}$ and $\mathbf{U}_{\text{suf},k}$.
- **Counterexample**: [`erratum_rxGrad_paperRxCkOne_counterexample`](Papers/arxiv_2402_16415/Projections.lean) evaluates `paperRxCkOne` on the well-posed `1 × 1` configuration `unitSimConfig` ($N_t = N_r = M = N = 1$, $L = K = 1$, $\mathbf{Q} = 1$, $\boldsymbol{\phi} = 1$, $\boldsymbol{\psi} = 1$, $\tilde{\mathbf{G}} = 1$). The exact Wirtinger gradient entry `rxWirtingerGrad unitSimConfig G 1 1 1 0 0` is strictly positive real, whereas `(paperRxCkOne unitSimConfig G 1 1 1)ᴴ 0 0` has strictly negative real part and strictly positive imaginary part, and therefore cannot represent the Euclidean gradient of `objFn`.
- **Repair**: [`rxGradMat`](Papers/arxiv_2402_16415/Gradients.lean) defines the conformable layerwise matrix $\mathbf{U}_{\text{pre},k} \bar{\mathbf{G}} \mathbf{P} \mathbf{Q} \mathbf{P}^{\mathrm{H}} \bar{\mathbf{G}}^{\mathrm{H}} \mathbf{U}_{\text{suf},k}^{\mathrm{H}} \mathbf{K} \mathbf{U}_{\text{suf},k}$ for arbitrary $(N_t, N_r, M, N, L, K)$, and [`hasGradientAt_objFn_rx`](Papers/arxiv_2402_16415/Gradients.lean) proves that `gradRx` is the exact real Euclidean gradient of the objective with respect to $\boldsymbol{\psi}$.

### 2. Omitted Terms in Proposition 1 (Lipschitz Continuity of Objective Gradients)

- **Source location**: `StackedMIMOCapacity.tex`, Section IV.A (Proposition 1) and Appendix B.
- **Issue**: In the bound for $\|\nabla_{\mathbf{Q}} f(\mathbf{Q}^1, \boldsymbol{\phi}^1, \boldsymbol{\psi}^1) - \nabla_{\mathbf{Q}} f(\mathbf{Q}^2, \boldsymbol{\phi}^2, \boldsymbol{\psi}^2)\|_F$, the right-hand side of Proposition 1 contains only phase-difference terms $\sum_{l=1}^L L_{\mathbf{Q},\boldsymbol{\phi}_l} \|\boldsymbol{\phi}_l^1 - \boldsymbol{\phi}_l^2\| + \sum_{k=1}^K L_{\mathbf{Q},\boldsymbol{\psi}_k} \|\boldsymbol{\psi}_k^1 - \boldsymbol{\psi}_k^2\|$ and omits the covariance difference $\|\mathbf{Q}^1 - \mathbf{Q}^2\|_F$, even though $\nabla_{\mathbf{Q}} f(\mathbf{Q}, \boldsymbol{\phi}, \boldsymbol{\psi}) = \bar{\mathbf{H}}^{\mathrm{H}} (\mathbf{I}_{N_r} + \bar{\mathbf{H}} \mathbf{Q} \bar{\mathbf{H}}^{\mathrm{H}})^{-1} \bar{\mathbf{H}}$ depends explicitly on $\mathbf{Q}$. In addition, Appendix B drops the $1/N_0$ scaling factors when bounding $\bar{\mathbf{H}}$ in terms of $\mathbf{H}$ and omits the resolvent-difference term $\|\mathbf{K}_1 - \mathbf{K}_2\|_F$ and off-layer phase differences in the phase-gradient bounds.
- **Counterexample**: [`erratum_prop1_covGrad_rhs_counterexample`](Papers/arxiv_2402_16415/Smoothness.lean) evaluates `covGrad` on `unitSimConfig` at $\mathbf{Q}^1 = 0$ and $\mathbf{Q}^2 = 1$ with identical phases $\boldsymbol{\phi}^1 = \boldsymbol{\phi}^2 = 1$ and $\boldsymbol{\psi}^1 = \boldsymbol{\psi}^2 = 1$. Because the phases coincide, `paperProp1CovGradRhs` evaluates to `0`, whereas $\|\nabla_{\mathbf{Q}} f(\mathbf{Q}^1, 1, 1) - \nabla_{\mathbf{Q}} f(\mathbf{Q}^2, 1, 1)\|_F > 0$.
- **Repair**: [`norm_covGrad_sub_le`](Papers/arxiv_2402_16415/ChannelBounds.lean) and [`norm_gradTx_sub_le`](Papers/arxiv_2402_16415/Smoothness.lean), [`norm_gradRx_sub_le`](Papers/arxiv_2402_16415/Smoothness.lean) establish the complete multi-block Lipschitz bounds including `covGradLipQ * ‖Q₁ - Q₂‖`, `gradTxLipQ * ‖Q₁ - Q₂‖`, and `gradRxLipQ * ‖Q₁ - Q₂‖`, with explicit $1/N_0$ dependence throughout.

### 3. Point-Dependent Smoothness Parameter `Λ` in Theorem 1

- **Source location**: `StackedMIMOCapacity.tex`, Section IV.A (Theorem 1) and Appendix C.
- **Issue**: Theorem 1 defines the smoothness parameter $\Lambda$ using point-dependent quantities such as $\|\bar{\mathbf{H}}\|_F$ and $\|\mathbf{K}\|_F$ (which vary with $(\mathbf{Q}, \boldsymbol{\phi}, \boldsymbol{\psi})$) together with unscaled expressions that omit $1/N_0$ factors. Evaluated at $(\mathbf{Q}, \boldsymbol{\phi}, \boldsymbol{\psi}) = (0, 1, 1)$ with small noise variance $N_0 = 0.01$, the paper's formula `paperThm1Lambda` fails the Lipschitz gradient inequality $\|\nabla f(x_1) - \nabla f(x_2)\| \le \Lambda \|x_1 - x_2\|$.
- **Counterexample**: [`erratum_thm1_paperLambda_counterexample`](Papers/arxiv_2402_16415/Smoothness.lean) constructs a well-posed `1 × 1` configuration with $N_0 = 0.01$, $\mathbf{Q}_1 = 0$, and $\mathbf{Q}_2 = 1$, proving $\|\nabla f(x_1) - \nabla f(x_2)\| > \text{paperThm1Lambda}(x_1) \, \|x_1 - x_2\|$.
- **Repair**: [`smoothnessConst`](Papers/arxiv_2402_16415/Smoothness.lean) constructs a uniform, point-independent Lipschitz constant over the compact feasible set `simFeasibleSet cfg` and its convex polydisk relaxation `polydiskFeasibleSet cfg`, and [`isSmoothOn_objFnState_polydisk`](Papers/arxiv_2402_16415/Smoothness.lean) and [`isSmoothOn_objFnState`](Papers/arxiv_2402_16415/Smoothness.lean) prove global Lipschitz continuity of `gradState`.

### 4. Step-Size Lower Bound in Theorem 2 and Convexity Assumption in Appendix D

- **Source location**: `StackedMIMOCapacity.tex`, Section IV.A (Theorem 2) and Appendix D.
- **Issue**:
  1. Theorem 2 assumes only $0 < \mu_n^q < 1/\Lambda$ without a uniform positive lower bound $0 < \mu_{\min} \le \mu_n^q$. Without $\mu_{\min} > 0$, step sizes can decay summably (for instance $\mu_n^q = 2^{-(n+2)}$) so that projected gradient ascent stalls at a non-critical point.
  2. Appendix D characterizes optimality of the phase updates $\boldsymbol{\phi}_{l,n+1}, \boldsymbol{\psi}_{k,n+1}$ via the convex variational inequality $\langle -\nabla_{\boldsymbol{\phi}_l} f, \boldsymbol{\phi}_l - \boldsymbol{\phi}_{l,n+1} \rangle \le 0$ for all $\boldsymbol{\phi}_l \in \Phi_l$, which does not hold on the non-convex unit-modulus torus $\Phi_l = \{z \in \mathbb{C}^{M} : |z_m| = 1\}$.
- **Counterexamples**:
  - [`erratum_thm2_vanishing_stepsize_counterexample`](Papers/arxiv_2402_16415/Convergence.lean) exhibits a smooth three-block objective with $L = 1$ and step sizes $\mu_n = 2^{-(n+2)} \in (0, 1/L)$ whose projected ascent iterates converge to $x^* = (1/2, 0, 0)$, whereas the metric projection onto $[0, 1]$ at $x^* + \mu^* \nabla f(x^*)$ differs from $x^*$ for every $\mu^* > 0$.
  - [`erratum_appD_torus_convex_vi_counterexample`](Papers/arxiv_2402_16415/Convergence.lean) shows that at the Riemannian stationary point $\boldsymbol{\phi}^* = 1 \in \Phi_1$ for gradient $g = 1$ (where $\operatorname{Im}(\overline{g_{l,m}} \boldsymbol{\phi}^*_{l,m}) = 0$), choosing $\boldsymbol{\phi} = -1 \in \Phi_1$ yields $\operatorname{Re}\langle -g, \boldsymbol{\phi} - \boldsymbol{\phi}^* \rangle = 2 > 0$.
- **Repair**: [`algoOne_convergence_and_criticality`](Papers/arxiv_2402_16415/Convergence.lean) requires uniform step-size bounds $0 < \mu_{\min} \le \mu_n^q \le \mu_{\max}$ with $\Lambda \mu_{\max} < 1$ and proves convergence to a cluster point satisfying [`IsCriticalPoint`](Papers/arxiv_2402_16415/Convergence.lean), which combines the convex variational inequality on `covFeasibleSet cfg` with Riemannian unit-modulus stationarity $\operatorname{Im}(\overline{\nabla_{\boldsymbol{\phi}_l} f(x^*)_m} \boldsymbol{\phi}^*_{l,m}) = 0$ and $\operatorname{Im}(\overline{\nabla_{\boldsymbol{\psi}_k} f(x^*)_n} \boldsymbol{\psi}^*_{k,n}) = 0$.
