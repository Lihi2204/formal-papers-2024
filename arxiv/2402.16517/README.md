# Discovering Artificial Viscosity Models for Discontinuous Galerkin Approximation of Conservation Laws using Physics-Informed Machine Learning

- **Authors**: Matteo Caldana, Paola F. Antonietti, Luca Dede'
- **Source**: `arXiv:2402.16517v2` (*Journal of Computational Physics*, 2024, DOI: `10.1016/j.jcp.2024.113476`)
- **Umbrella module**: `Papers/arxiv_2402_16517.lean` (`Papers.arxiv_2402_16517`)
- **Namespace**: `Papers.arxiv_2402_16517`

---

## Formalization Notes

The notes below record four mathematical statement discrepancies (Items 1–4) and two semi-discrete DG formulation clarifications (Item 5) identified in the compiled LaTeX source (`main.tex`, lines 1–1301) of:

> Matteo Caldana, Paola F. Antonietti, and Luca Dede', *"Discovering Artificial Viscosity Models for Discontinuous Galerkin Approximation of Conservation Laws using Physics-Informed Machine Learning"*, `arXiv:2402.16517v2` (*Journal of Computational Physics*, DOI `10.1016/j.jcp.2024.113476`).

For each of Items 1–4 below, the formalization provides both the literal printed expression and the intended mathematical formulation on canonical carriers, together with a compiling Lean counterexample satisfying the standing assumptions of the paper and a proof of the amended statement. All proofs rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Column-2 Momentum-Flux Entry Order in the 2D Compressible Euler System (`Eq. (11)`)

- **Compiled source location (`arXiv:2402.16517v2`)**: Section 2.4, Eq. (11) (`main.tex` lines 312–319).
- **Note**: For conserved state $\boldsymbol{u} = [\rho,\; \rho v_1,\; \rho v_2,\; e]^\top \in \mathbb{R}^4$ with velocity $\boldsymbol{v} = [v_1, v_2]^\top$ and ideal-gas pressure $p = (\gamma - 1)(e - \frac{1}{2}\rho \|\boldsymbol{v}\|_2^2)$, the displayed $4 \times 2$ convective flux matrix prints
  $$
  \boldsymbol{f}_{\mathrm{lit}}(\boldsymbol{u}) =
  \begin{bmatrix}
    \rho v_1 & \rho v_2 \\
    \rho v_1^2 + p & \rho v_2^2 + p \\
    \rho v_1 v_2 & \rho v_1 v_2 \\
    v_1(e + p) & v_2(e + p)
  \end{bmatrix},
  $$
  transposing rows 2 and 3 of the second column relative to the symmetric Euler momentum-flux tensor $\rho \boldsymbol{v} \otimes \boldsymbol{v} + p I_2$, whose second column is $[\rho v_2,\; \rho v_1 v_2,\; \rho v_2^2 + p,\; v_2(e + p)]^\top$.
- **Counterexample on admissible 2D Euler states (`Papers/arxiv_2402_16517/ConvectiveFluxes.lean`)**:
  - `Papers.arxiv_2402_16517.euler2DFluxLiteral` formalizes the printed $4 \times 2$ matrix in Eq. (11), and `Papers.arxiv_2402_16517.euler2DContactWave` defines the smooth, $(1, 1)$-periodic $x_2$-traveling contact wave on $\Omega = (0, 1)^2 \times (0, 1]$ with $\gamma = 7/5$ (`eulerHeatRatio`), strictly positive density $\rho(\boldsymbol{x}, t) = 2 + \sin(2\pi(x_2 - t)) \ge 1$, velocity $\boldsymbol{v} = (0, 1)^\top$, and uniform pressure $p = 1 > 0$ (`euler2DContactWave_admissible_and_periodic`).
  - `Papers.arxiv_2402_16517.not_isStrongConvectionDiffusionSol_euler2DFluxLiteral_contactWave` proves that `euler2DContactWave` fails the strong conservation law Eq. (1) (`IsStrongConvectionDiffusionSol`) under `euler2DFluxLiteral` because the $x_1$-momentum equation acquires a nonzero spurious derivative $\partial_{x_2}(\rho v_2^2 + p) = 2\pi \neq 0$ at $(\boldsymbol{x}, t) = ((1/2, 1/2), 1/2)$.
- **Amended formulation and theorems (`Papers/arxiv_2402_16517/ConvectiveFluxes.lean`)**:
  - `Papers.arxiv_2402_16517.euler2DFlux` defines the physical 2D Euler flux with second column $[\rho v_2,\; \rho v_1 v_2,\; \rho v_2^2 + p,\; v_2(e + p)]^\top$.
  - `Papers.arxiv_2402_16517.isStrongConvectionDiffusionSol_euler2DContactWave` proves that `euler2DContactWave` is an exact classical strong solution on $(0, 1)^2 \times (0, 1]$ under `euler2DFlux`, and `euler2DFlux_stateRot`, `euler2DFlux_embedX1`, and `euler2DFlux_embedX2` establish full $O(2)$ rotational/reflectional equivariance and exact planar reductions to the 1D Euler flux Eq. (8) along both coordinate axes.

---

### 2. Upper-Limit Operator (`max` vs. `min`) in Viscosity Thresholding (`Eq. (12)`)

- **Compiled source location (`arXiv:2402.16517v2`)**: Section 3.1, Eq. (12) (`main.tex` line 335; cf. surrounding text at lines 332–333, 338, and 374).
- **Note**: Sections 3.1 and 3.2 state that the element viscosity $\mu_K$ must vanish or remain small where the solution is smooth, avoid over-dissipative large values, and impose $\mu_{\max}(t) = c_{\max} \frac{h}{k} \max_{\boldsymbol{x} \in K} |\boldsymbol{f}'(u_h(\boldsymbol{x}, t))|$ as an upper limit ensuring at-most-linear $O(h/k)$ viscous scaling. Displayed Eq. (12), however, prints $\mu_K^{\mathrm{bnd}}(\boldsymbol{x}, t) = \max\{\max_{\boldsymbol{x} \in K} \mu_K(\boldsymbol{x}, t), \mu_{\max}(t)\}$ instead of $\min\{\max_{\boldsymbol{x} \in K} \mu_K(\boldsymbol{x}, t), \mu_{\max}(t)\}$.
- **Counterexample (`Papers/arxiv_2402_16517/ArtificialViscosity.lean`)**:
  - `Papers.arxiv_2402_16517.viscThresholdLiteral` formalizes the printed $\max$ formula, and `Papers.arxiv_2402_16517.viscThresholdLiteral_breaks_upper_and_zero` evaluates it on 1D unit linear advection ($c_{\max} = 1/2$, $h = 1/10$, $k = 1$, $|\boldsymbol{f}'| = 1$, so $\mu_{\max} = 1/20 > 0$), proving both that `viscThresholdLiteral` fails to vanish on a smooth cell with zero shock indicator (`viscThresholdLiteral 0 (1/20) = 1/20 ≠ 0`) and that it exceeds $\mu_{\max}$ when the raw indicator is $\mu_K = 1$.
- **Amended formulation and theorems (`Papers/arxiv_2402_16517/ArtificialViscosity.lean`)**:
  - `Papers.arxiv_2402_16517.viscThreshold` formalizes $\min\{\sup_K \mu_K, \mu_{\max}\}$ and satisfies `viscThreshold_le_upper`, `viscThreshold_le_cell`, `viscThreshold_nonneg`, and `viscThreshold_zero_left` (used in `evBoundedViscosity_le_viscMax` and `evBoundedViscosity_zero`).

---

### 3. Indicator Parenthesization in the Overshoot/Undershoot Metric (`Eq. (20)`)

- **Compiled source location (`arXiv:2402.16517v2`)**: Section 4.1, Eq. (20) (`main.tex` lines 498–503 vs. line 505).
- **Note**: Displayed Eq. (20) writes
  $$
  \mathrm{o/u}(t^n) = \bigl\|\boldsymbol{U}^n \mathbbm{1}_{\boldsymbol{U}^n > \max \boldsymbol{U}^n_{\mathrm{ref}}} - \max \boldsymbol{U}^n_{\mathrm{ref}}\bigr\|_q + \bigl\|\boldsymbol{U}^n \mathbbm{1}_{\boldsymbol{U}^n < \min \boldsymbol{U}^n_{\mathrm{ref}}} - \min \boldsymbol{U}^n_{\mathrm{ref}}\bigr\|_q,
  $$
  multiplying only $\boldsymbol{U}^n$ by the indicator function before subtracting the reference extremum, whereas line 505 specifies restricting computation to the entries of $\boldsymbol{U}^n$ that satisfy the indicator condition. Under the literal parenthesization, entries without overshoot or undershoot contribute $|0 - \max \boldsymbol{U}^n_{\mathrm{ref}}|^q$ and $|0 - \min \boldsymbol{U}^n_{\mathrm{ref}}|^q$ rather than $0$.
- **Counterexample (`Papers/arxiv_2402_16517/PhysicsInformedTraining.lean`)**:
  - `Papers.arxiv_2402_16517.overshootUndershootLiteral` formalizes the literal displayed expression, and `Papers.arxiv_2402_16517.overshootUndershootLiteral_ne_zero_exact_fin2` proves that at $q = 1$ (`main.tex` line 521) on two degrees of freedom with identical state and reference vectors $\boldsymbol{U}^n = \boldsymbol{U}^n_{\mathrm{ref}} = [1, 2]^\top$, `overshootUndershootLiteral 1 ![1, 2] ![1, 2] = 6 ≠ 0`.
- **Amended formulation and theorems (`Papers/arxiv_2402_16517/PhysicsInformedTraining.lean`)**:
  - `Papers.arxiv_2402_16517.overshootUndershootMetric` restricts each component to its positive overshoot $\max(U_i^n - \max \boldsymbol{U}^n_{\mathrm{ref}}, 0)$ (`overshootVec`) and positive undershoot $\max(\min \boldsymbol{U}^n_{\mathrm{ref}} - U_i^n, 0)$ (`undershootVec`), and `overshootUndershootMetric_eq_zero_iff` proves for every $q > 0$ that `overshootUndershootMetric q u uRef = 0` if and only if every entry $u_i$ lies in $[\min \boldsymbol{u}_{\mathrm{ref}}, \max \boldsymbol{u}_{\mathrm{ref}}]$.

---

### 4. Best-Loss State Update and Instability-Rollback Ordering in Algorithm 1

- **Compiled source location (`arXiv:2402.16517v2`)**: Section 4.2, Algorithm 1 (`main.tex` lines 530, 537, and 545–550 vs. prose at lines 577 and 592).
- **Note**: In Algorithm 1, line 2 initializes $L_{\mathrm{best}} \gets \infty$, lines 16–17 test `if L_test < L_best then θ* ← θ` without updating $L_{\mathrm{best}} \gets L_{\mathrm{test}}$, and lines 18–20 place the instability recovery test `else if L_test > L_max` ($L_{\max} = 10^{30}$, line 577) in the `else` branch. Because every finite $L_{\mathrm{test}} \in \mathbb{R}$ satisfies $L_{\mathrm{test}} < \infty$, the `else if` rollback branch is never entered while $L_{\mathrm{best}} = \infty$, and an unstable evaluation $L_{\mathrm{test}} > L_{\max}$ overwrites the saved checkpoint $\boldsymbol{\theta}^*$ instead of restoring $\boldsymbol{\theta} \gets \boldsymbol{\theta}^*$ and halving the learning rate (`main.tex` lines 577, 592). In addition, line 9 (`main.tex` line 537) writes `for j in j N_B, ..., min{N_p, (i + 1) N_B}` using the inner index $j$ rather than the batch index $i$ in the batch lower bound.
- **Counterexample (`Papers/arxiv_2402_16517/PhysicsInformedTraining.lean`)**:
  - `Papers.arxiv_2402_16517.checkpointTestStepLiteral` formalizes lines 16–21 of Algorithm 1 verbatim on `TrainingCheckpoint` (with `bestLoss : WithTop ℝ` initialized to `⊤`).
  - `Papers.arxiv_2402_16517.checkpointTestStepLiteral_unreachable_rollback` (with concrete parameter witness `checkpointTestStepLiteral_unreachable_rollback_fin2`) proves that starting from `TrainingCheckpoint.init θ₀ (1 / 1000)` (`lr = 10^{-3}`, line 571) with threshold `defaultMaxLossThreshold = 10^30` and unstable test loss $L_{\mathrm{test}} = 2 \cdot 10^{30} > L_{\max}$, `checkpointTestStepLiteral` leaves `bestLoss = ⊤`, overwrites `bestParams` with the unstable candidate $\theta_{\mathrm{bad}} \neq \theta_0$, and leaves `learningRate = 1 / 1000` unreduced.
- **Amended formulation and theorems (`Papers/arxiv_2402_16517/PhysicsInformedTraining.lean`)**:
  - `Papers.arxiv_2402_16517.checkpointTestStep` tests `lMax < lTest` first (restoring `params := ckpt.bestParams` and halving `learningRate`) and updates `bestLoss := (lTest : WithTop ℝ)` alongside `bestParams := ckpt.params` when `(lTest : WithTop ℝ) < ckpt.bestLoss`, satisfying `checkpointTestStep_of_unstable` and the multi-epoch invariant theorem `checkpointEpochRollout_invariants`. Batch slicing is formalized with zero-based range $[i N_B, \min(N_p, (i + 1) N_B))$ in `minibatchIndices`, satisfying `pairwiseDisjoint_minibatchIndices`, `biUnion_minibatchIndices`, and `sum_minibatch_perm_eq`.

---

### 5. Semi-Discrete SIPG Viscous Consistency Factor and Rectangular Interface Jumps (Section 2.1, Eqs. (2)–(3))

- **Compiled source location (`arXiv:2402.16517v2`)**: Section 2.1, Eq. (2) and Eq. (3) (`main.tex` lines 162–215).
- **Viscous coefficient in interior-face consistency and symmetry terms (`Papers/arxiv_2402_16517/DiscontinuousGalerkin.lean`)**: In the display for $\mathscr{A}_h$ in Section 2.1 (`main.tex` line 206), the interior-face consistency and symmetry terms are written as $-\sum_{F \in \mathring{\mathcal{E}}_h} \int_F (\{\!\{\nabla \boldsymbol{u}_h\}\!\} : [\![\boldsymbol{v}_h]\!] + [\![\boldsymbol{u}_h]\!] : \{\!\{\nabla \boldsymbol{v}_h\}\!\})\,\mathrm{d}\Sigma$, omitting the viscosity coefficient $\mu(\boldsymbol{u}_h)$ present in the volume and penalty terms. In `Papers.arxiv_2402_16517.dgViscousForm`, the formalization includes $\mu$ in these interior-face averages via `F.viscGradAvg μ`, restoring standard SIPG consistency with $-\nabla \cdot (\mu(\boldsymbol{u})\nabla \boldsymbol{u})$ so that $\mathscr{A}_h$ vanishes when $\mu = 0$ and strong periodic solutions satisfy the semi-discrete weak formulation (`strong_sol_1d_periodic_weak_consistency`).
- **Rectangular outer product for general $m \neq d$ (`Papers/arxiv_2402_16517/DiscontinuousGalerkin.lean`)**: Section 2.1 defines the vector interface jump using the symmetric outer product $\boldsymbol{q} \odot \boldsymbol{n} = \frac{1}{2}(\boldsymbol{q} \otimes \boldsymbol{n} + \boldsymbol{n} \otimes \boldsymbol{q})$, which requires $\boldsymbol{q}$ and $\boldsymbol{n}$ to share the same dimension ($m = d$). Because conservation-law systems in the paper have $m$ conserved variables in $d$ spatial dimensions with $m \neq d$ (e.g., $m = 3, d = 1$ in Eq. (8) and $m = 4, d = 2$ in Eq. (11)), `Papers.arxiv_2402_16517.stabilizedFlux`, `dgConvectiveForm`, and `dgViscousForm` use the rectangular outer product `vecOuterProd` ($\boldsymbol{q} \otimes \boldsymbol{n} \in \mathbb{R}^{m \times d}$), while `symOuterProd` is also formalized for the square $m = d$ case and shown to agree with `vecOuterProd` when $d = m = 1$.

## Source & Attribution

- **Title**: *Discovering Artificial Viscosity Models for Discontinuous Galerkin Approximation of Conservation Laws using Physics-Informed Machine Learning*
- **Author(s)**: Matteo Caldana, Paola F. Antonietti, Luca Dede'
- **Copyright**: Copyright © 2024 Matteo Caldana, Paola F. Antonietti, Luca Dede' (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16517v2 (`arXiv:2402.16517v2`); DOI: https://doi.org/10.1016/j.jcp.2024.113476
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

This directory formalizes the mathematical models, numerical discretizations, neural-viscosity operators, physics-informed training algorithms, analytical benchmark configurations, and smooth convergence scaling laws of `arXiv:2402.16517v2` (`main.tex`, lines 1–1301).

- **Scope boundary**:
  - **Included**: Strong nonlinear convection–diffusion conservation laws with mixed Dirichlet/Neumann and periodic boundary conditions; broken multivariate polynomial finite element spaces $X_k^h$ and $\boldsymbol{V}_k^h = [X_k^h]^m$; DG interface average/jump calculus, Rusanov stabilized numerical fluxes, semi-discrete symmetric interior-penalty DG (SIPG) weak and algebraic formulations, positive-definite mass matrices, adaptive CFL time-stepping, and third-order Strong Stability Preserving Runge–Kutta (SSPRK3) linear-invariant conservation; physical flux families in 1D and 2D (linear advection, viscous Fourier decay, inviscid Burgers, 1D/2D compressible Euler eigenstructure and $O(2)$ equivariance, and non-convex 2D KPP); viscosity thresholding, 3-step globally continuous piecewise-linear smoothing, scalar entropy pairs and Entropy Viscosity (EV), smooth FNN activations (`softplus`, `silu`, `elu`, `gelu`), nodal feature statistics, and parameter-free neural viscosity output rescaling; differentiable closed-loop DG-viscosity rollouts, discrete $q$-norm trajectory loss and regularizers, decoupled weight-decay AdamW, minibatch partitioning, plateau learning-rate scheduling, stability-guarded checkpoint rollback, and adaptive multi-step horizon growth; analytical initial data and exact solutions of Test Cases 1–9; sharp $O(h^{k+1})$ broken-polynomial $L^2((0, 1))$ Taylor approximation and smoothed neural-viscosity $O(h^{k+1})$ preservation; and a concrete multi-cell ($N = 4$, $k = 1$, $8$ Legendre DOFs, $19$ features, $85$ trainable parameters) end-to-end synthesis.
  - **Outside formal scope**: Empirical random hyperparameter search tables in Section 4.3 (Tables 1–2) and floating-point PyTorch simulation figures and cumulative error tables in Section 5 (Figures 5–18 and Tables 3–8) report numerical experiments rather than mathematical theorems.

---

## Section-to-Module Mapping

| Paper section (`arXiv:2402.16517v2`) | Module | Key declarations |
|:--- |:--- |:--- |
| **Sec. 2** — Strong conservation laws, boundary conditions, broken FE spaces, CFL (Eqs. (1), (5)) | `Papers/arxiv_2402_16517/Defs.lean` | `coordPartial`, `spatialGradMatrix`, `convectionDiffusionFlux`, `IsStrongConvectionDiffusionSol`, `IsMixedBoundaryPartition`, `HasMixedDirichletNeumannBC`, `HasSpatialPeriod`, `brokenPolySubmodule`, `brokenVecPolySubmodule`, `frobeniusInner`, `cflTimeStep`, `courantNumber`, `vecQNorm`, `TrainingCheckpoint` |
| **Sec. 2.1** — Interface calculus, Rusanov flux, semi-discrete SIPG weak form (Eqs. (2)–(3)) | `Papers/arxiv_2402_16517/DiscontinuousGalerkin.lean` | `dg_interface_product_identity`, `stabilizedFlux`, `rusanovScalarFlux_mono_left`, `rusanovScalarFlux_anti_right`, `dgViscousForm`, `dgConvectiveForm`, `IsSemiDiscreteDGSol`, `semiDiscreteDG_mass_conservation`, `strong_sol_1d_periodic_weak_consistency` |
| **Sec. 2.2–2.3** — Algebraic mass/stiffness system, adaptive CFL, SSPRK3 (Eqs. (4)–(5)) | `Papers/arxiv_2402_16517/AlgebraicAndTimeStepping.lean` | `basisExpansion`, `dgMassMatrix_posDef`, `isAlgebraicDGSol_iff_weak_on_span`, `dgMassMatrix_localLegendreBasis1D_posDef`, `courantNumber_cflTimeStep_le_cfl_div_sq`, `tendsto_cflTimeStep_atTop_nhds_zero`, `shuOsherStages_rk3_preserves_linearInvariant` |
| **Sec. 2.4 & Sec. 5** — 1D/2D convective fluxes, Euler hyperbolicity & $O(2)$ equivariance, Test Cases 1–9 (Eqs. (6)–(11), (23)) | `Papers/arxiv_2402_16517/ConvectiveFluxes.lean` | `advectionFlux`, `isStrongConvectionDiffusionSol_advectionDiffusion1DMode`, `burgers1DFlux`, `euler1DFlux`, `euler1DJacobian_mulVec_rightEigenvectors`, `det_euler1DRightEigenvectors_pos`, `kpp2DFlux`, `not_convexOn_sin_univ`, `euler2DFlux`, `euler2DFlux_stateRot`, `isStrongConvectionDiffusionSol_euler2DContactWave`, `testCase1ExactSol_isStrongSol`, `testCase2ExactSol_isStrongSol`, `testCase34Init`, `sodInitCons_pos`, `shuOsherInitCons_admissible`, `riemann2DConfig12Cons_pos` |
| **Sec. 3.1–3.4 & Sec. 4.3** — Viscosity thresholding, 3-step $P^1$ smoothing, Entropy Viscosity, smooth FNNs, neural viscosity rescaling (Eqs. (12)–(14), Sec. 3.4) | `Papers/arxiv_2402_16517/ArtificialViscosity.lean` | `viscMax`, `viscThreshold`, `vertexPatchAvg`, `simplexLinearInterp`, `piecewiseLinear1D`, `continuous_piecewiseLinear1D`, `IsScalarEntropyPair`, `entropy_conservation_of_strongSol`, `evBoundedViscosity`, `softplus`, `gelu`, `evalSoftplusFNN`, `paramSoftplusFNN`, `contDiff_uncurry_paramSoftplusFNN`, `classicSupervisedLoss_eq_zero_iff`, `nodalStats4`, `neuralInputDim`, `globalLinearScale_mem_Icc`, `neuralCellViscosity_smooth_bound`, `neuralCellViscosity_shock_regime`, `onlineNeuralViscosity1D_continuous_and_bounded` |
| **Sec. 4.1–4.2** — Differentiable rollout, PIML trajectory loss & metrics, AdamW, minibatches, plateau scheduler, rollback, adaptive horizon (Eqs. (15)–(22), Algorithm 1) | `Papers/arxiv_2402_16517/PhysicsInformedTraining.lean` | `closedLoopRollout`, `policyRollout`, `differentiable_policyRollout`, `contDiff_policyRollout`, `stateErrorMetric`, `gradErrorMetric`, `jumpErrorMetric`, `overshootUndershootMetric_eq_zero_iff`, `abs_mass_drift_le_sum_massVariationMetric`, `viscPenalizationMetric`, `isMinOn_pimlTrajectoryLoss`, `pimlPaperTrajectoryLoss1_nonneg`, `adamWStep_denom_pos`, `sum_minibatch_perm_eq`, `iterate_plateauSchedulerStep_of_le`, `checkpointEpochRollout_invariants`, `targetN_le_multiStepHorizon` |
| **Sec. 3.4, Sec. 5.1 & Synthesis** — Broken-Taylor $O(h^{k+1})$ $L^2$ convergence, smoothed neural viscosity $O(h^{k+1})$ scaling, and 4-cell end-to-end synthesis | `Papers/arxiv_2402_16517/ConvergenceAndSynthesis.lean` | `cellTaylorPoly1D`, `brokenTaylorInterp1D_mem_brokenPolySubmodule`, `brokenTaylorInterp1D_l2_bound`, `cellTaylorPoly1D_periodic_jump_bound`, `onlineNeuralViscosity1D_smooth_rate`, `testCase1_brokenTaylor_l2_bound`, `testCase1_onlineNeuralViscosity1D_smooth_rate`, `discreteMass4_eq_integral_basisExpansion`, `neuralViscosity_endToEnd_synthesis` |

---

## Formalization Notes and Notation Conventions

Four mathematical statement discrepancies in `arXiv:2402.16517v2` — column-2 entry order in the 2D Euler flux (Eq. (11)), $\max$ vs. $\min$ upper-limit thresholding (Eq. (12)), indicator parenthesization in the overshoot/undershoot metric (Eq. (20)), and best-loss update / rollback ordering in Algorithm 1 — together with the two Section 2.1 semi-discrete SIPG clarifications (including $\mu$ in interior-face viscous averages via `F.viscGradAvg μ` and using rectangular `vecOuterProd` for general $m \neq d$) are documented in `## Formalization Notes`.

Routine index and domain notation conventions made explicit in the formalization include parameterizing $\boldsymbol{V}_k^h = [X_k^h]^m$ by the conserved state dimension $m$ (`brokenVecPolySubmodule`, cf. `main.tex` line 187 vs. lines 137 and 226), integrating the broken volume gradient term elementwise over $K \in \mathcal{K}_h$ (`dgViscousForm`, cf. `main.tex` line 204 vs. line 213), and indexing vector-valued basis expansions $\sum_{i=1}^I U_i(t)\boldsymbol{\varphi}_i$ by $\boldsymbol{U}(t) \in \mathbb{R}^I$ (`basisExpansion`, cf. `main.tex` lines 222–226).
