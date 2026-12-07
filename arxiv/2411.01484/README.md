# Optimal Control of Discrete-Time Nonlinear Systems (`arXiv:2411.01484`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Chuanzhi Lv, Xunmin Yin, Hongdan Li, and Huanshui Zhang,
*Optimal control of discrete-time nonlinear systems*, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This section records a statement discrepancy observed when formalizing Chuanzhi Lv, Xunmin Yin,
Hongdan Li, and Huanshui Zhang, *Optimal control of discrete-time nonlinear systems*
(`T-arXiv.tex`, `arXiv:2411.01484v3`, dated `2025-03-31`).

### 1. Costate time index in the auxiliary equilibrium condition (`T-arXiv.tex`, Section III-A, Eq. `(8)`, line 194)

- **Source location:** `T-arXiv.tex` (`arXiv:2411.01484`),
  Section III-A, Eq. `(8)` (line 194), referring to the auxiliary optimal control problem,
  Eqs. `(5)–(6)` (lines 180–184), and backward costate Eq. `(7)` (lines 192–196).
- **Discrepancy:** For the auxiliary optimal control problem
  $$J_M(\upsilon) = \sum_{i=0}^{M-1}\left[J(x_0, z_i) + \frac{1}{2}\upsilon_i^\top R \upsilon_i\right] + J(x_0, z_M), \qquad z_{i+1} = z_i + \upsilon_i,\quad z_0 = \eta,$$
  with costate recursion $\gamma_i = \gamma_{i+1} + \nabla J(x_0, z_i)$ and terminal condition
  $\gamma_M = \nabla J(x_0, z_M)$ (Eq. `(7)`), one has
  $\gamma_i = \sum_{j=i}^{M} \nabla J(x_0, z_j)$. Because $z_j = \eta + \sum_{k=0}^{j-1} \upsilon_k$
  depends on $\upsilon_i$ only for future stages $j \ge i + 1$ (consistent with the prose on
  line 186 noting that $\upsilon_i$ minimizes $\sum_{j=i+1}^{M} J(x_0, z_j)$), differentiating
  $J_M$ with respect to $\upsilon_i$ for symmetric $R$ yields
  $$\nabla_{\upsilon_i} J_M(\upsilon) = R\upsilon_i + \sum_{j=i+1}^{M} \nabla J(x_0, z_j) = R\upsilon_i + \gamma_{i+1}.$$
  Eq. `(8)` (line 194) prints $0 = R\upsilon_i + \gamma_i$ with index
  $i$ instead of $i + 1$. Note also that for $M = 1$, a first-order Taylor expansion of the
  amended condition $0 = R\upsilon_0 + \gamma_1 = R\upsilon_0 + \nabla J(x_0, z_0 + \upsilon_0)$
  around $z_0$ directly produces the initial step
  $g_0(z_0) = (R + \nabla^2 J(x_0, z_0))^{-1}\nabla J(x_0, z_0)$ of Eq. `(11)` (line 204),
  whereas $0 = R\upsilon_0 + \gamma_0$ would double $\nabla J(x_0, z_0)$.
- **Formalized counterexample and amended statements**
  ([`OptimalControlDesign.lean`](Papers/arxiv_2411_01484/OptimalControlDesign.lean)):
  - `Papers.arxiv_2411_01484.equilibrium_printed_counterexample`: on the smooth, strictly convex
    reduced OCP instance $(N, n, m, M) = (1, 1, 1, 1)$ with $F(x, u) = x + u$,
    $\Phi(x, u) = \frac{1}{2}\|u\|^2$, $x_0 = 0$, $J = \mathrm{reducedCost}\,\Phi\,F\,1\,0$,
    $R = I \succ 0$, and $\eta = (1, 1)^\top$, proves that $\upsilon^*(0) = -\frac{1}{2}\eta$ is
    the unique strict global minimizer of $J_1(\eta, \cdot)$ and satisfies
    $R\upsilon_0^* + \gamma_1 = 0$, while $R\upsilon_0^* + \gamma_0 = \eta \ne 0$.
  - `Papers.arxiv_2411_01484.hasGradientAt_auxCost_coord` and
    `Papers.arxiv_2411_01484.gradient_auxCost_coord`: prove
    $\nabla_{\upsilon_i} J_M(\upsilon) = R\upsilon_i + \gamma_{i+1}$ for any differentiable $J$
    and symmetric $R$.
  - `Papers.arxiv_2411_01484.repaired_equilibrium_of_isLocalMin_auxCost`,
    `Papers.arxiv_2411_01484.auxCost_strict_min_of_repaired_equilibrium`, and
    `Papers.arxiv_2411_01484.auxCost_isMin_iff_repaired_equilibrium`: prove necessity of
    $0 = R\upsilon_i + \gamma_{i+1}$ at local minimizers and global optimality equivalence under
    convexity of $J$ and $R \succ 0$.
  - `Papers.arxiv_2411_01484.auxCost_quadratic_one_isMin_iff`: proves that for $M = 1$ on the
    second-order Taylor model of $J$, the repaired equilibrium condition yields the exact update
    $-\mathrm{innerStep}\,R\,H\,g\,0 = -(R + H)^{-1}g$ of Eq. `(11)`.

## Source & Attribution

- **Title:** Optimal control of discrete-time nonlinear systems
- **Authors:** Chuanzhi Lv, Xunmin Yin, Hongdan Li, and Huanshui Zhang (College of Electrical
  Engineering and Automation, Shandong University of Science and Technology; School of Control
  Science and Engineering, Shandong University)
- **Copyright:** Copyright © 2025 Chuanzhi Lv, Xunmin Yin, Hongdan Li, and Huanshui Zhang
  (retained under CC BY 4.0; the compiled manuscript footnote on line 72 of `T-arXiv.tex` also
  states: *"This work has been submitted to the IEEE for possible publication. Copyright may be
  transferred without notice, after which this version may no longer be accessible."*)
- **Source:** [https://arxiv.org/abs/2411.01484](https://arxiv.org/abs/2411.01484)
  (`arXiv:2411.01484`, dated `2025-03-31`; compiled LaTeX source in
  `T-arXiv.tex`,
  lines 1–554)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legalcode:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** The source work and this adaptation are provided without warranties
  of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** The Lean 4 modules
  ([`Papers/arxiv_2411_01484.lean`](Papers/arxiv_2411_01484/) and `Papers/arxiv_2411_01484/*.lean`)
  along with `README.md` are an AI-generated formalization adapted from the source
  preprint, translating its mathematical definitions, algorithms, statements, and proofs into Lean 4.
- **Non-Endorsement Notice:** No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Lean entrypoint:** [`Papers.arxiv_2411_01484`](Papers/arxiv_2411_01484/) (namespace
  `Papers.arxiv_2411_01484`)
- **Mathematical coverage:** Covers all formalizable mathematical definitions, algorithms, lemmas,
  theorems, remarks, and analytical application models in Sections II–IV of the compiled manuscript:
  - **OCP-to-OP trajectory reduction (Section II):** Stacked multi-input and scalar Euclidean
    control spaces, nonlinear rollout via `Dynamics.stateRollout`, equivalence between constrained
    OCP `(1)–(2)` and unconstrained OP `(4)` (Remark 1), stage-indexed Bolza specialization (line
    146), strict causal state dependence, and $C^r$ smoothness propagation.
  - **Auxiliary OCP & superlinear iterative solver (Section III-A):** Future-cost auxiliary OCP
    `(5)–(6)` and backward costate `(7)`, partial gradient formula
    $\nabla_{\upsilon_i} J_M(\upsilon) = R\upsilon_i + \gamma_{i+1}$, repaired optimality and
    stabilization theorems (plus a counterexample to the printed costate index in Eq. `(8)`),
    inner-outer quasi-Newton iteration `(9)–(11)`, exact operator power formula, $R$-quadratic
    contraction, global Q-superlinear convergence on positive-definite quadratic objectives, and
    local Q-superlinear convergence around strict second-order critical points of $C^2$ objectives.
  - **FBDE gradient & Hessian formulas (Sections III-B and III-C):** First-order Pontryagin
    Hamiltonian `(12)`, backward costate `(14)`, and exact gradient formula (Lemma 1, Eq. `(13)`)
    under $C^1$ regularity; row-indexed second-order Hamiltonian `(18)–(19)`, forward $\beta_k$
    `(20)` and backward $\alpha_k$ `(21)` multiplier recursions, and exact Hessian row and matrix
    formulas (Theorem 1, Eq. `(22)`) under $C^2$ regularity, in stage-indexed multi-input,
    time-invariant multi-input, and 1-to-1 scalar-control forms.
  - **Receding-horizon MPC, LQR benchmark & AGV tracking (Sections III-D and IV):** Algorithm 1
    FBDE second-order solver and closed-loop MPC rollout; analytical bridge of the Section IV-A
    scalar discrete-time LQR problem to `Matrix.lqrFiniteCost`, `Matrix.riccatiIter`, and
    `Matrix.lqrOptimalControl` with global Q-superlinear convergence instantiated on the paper's
    benchmark parameters ($a = 1.8, b = 0.9, q = 1, r = 3, p = 3, N = 15, \bar{R} = 0.1$,
    $x_0 \in \{1, 2, 3\}$); and Section IV-B continuous-time AGV kinematics `(30)` (with circular
    solutions), forward-Euler discretization `(31)` with consistency and $C^\infty$ smoothness,
    quadratic tracking cost `(32)`, unconditional FBDE gradient/Hessian evaluation, positive-definite
    Hessian along discrete-feasible reference trajectories, and local Q-superlinear convergence
    instantiated on the paper's circular tracking parameters ($\Delta = 0.05, N_p = 10$,
    $\mathcal{Q} = \mathrm{diag}[150, 150, 3]$, $\mathcal{R} = \mathrm{diag}[0.5, 0.5]$,
    $R = 0.1 I_{20 \times 20}$).
- **Non-formal exposition:** Empirical Matlab `fminunc`/`fmincon` runtime comparisons, plotted
  numerical figures, and indoor ROS/SLAM/LiDAR hardware robot experiments in Section IV (as well
  as narrative prose in Sections I and V) are outside mathematical theorem scope.

## Section-to-Module Mapping

| Manuscript Section (`T-arXiv.tex`) | Module | Key Declarations (`Papers.arxiv_2411_01484.*`) |
|:--- |:--- |:--- |
| §II Problem Statement (Eqs. `(1)–(2)`, Eq. `(4)`, Remark 1, Bolza note) | [`TrajectoryReduction.lean`](Papers/arxiv_2411_01484/TrajectoryReduction.lean) | `controlAt`, `stackControls`, `stackControlLinearEquiv`, `scalarToMultiControl`, `stageTrajectory`, `stateTrajectory`, `scalarTrajectory`, `IsOCPTrajectory`, `ocpCost`, `stageReducedCost`, `reducedCost`, `scalarReducedCost`, `bolzaStageCost`, `ocp_minimizer_iff_reducedCost_minimizer`, `stageReducedCost_bolzaStageCost`, `contDiff_stageReducedCost` |
| §III-A Optimal Control Design (Eqs. `(5)–(11)`, Remark 2) | [`OptimalControlDesign.lean`](Papers/arxiv_2411_01484/OptimalControlDesign.lean) | `auxTrajectory`, `auxCost`, `auxCostate`, `hasGradientAt_auxCost_coord`, `repaired_equilibrium_of_isLocalMin_auxCost`, `auxCost_isMin_iff_repaired_equilibrium`, `isMin_of_auxTrajectory_stabilizes`, `equilibrium_printed_counterexample`, `innerStep`, `iterStep`, `iterSeq`, `innerStep_ofLp_eq_sub_pow`, `exists_contraction_inv_add_mul`, `iterSeq_quadratic_error`, `tendsto_iterSeq_quadratic`, `isLittleO_iterSeq_quadratic`, `exists_ball_tendsto_and_isLittleO_iterSeq` |
| §III-B Computation of Gradient (Eq. `(12)`, Lemma 1 (Eqs. `(13)–(14)`)) & §III-C Computation of Hessian Matrix (Eqs. `(15)–(21)`, Theorem 1 (Eq. `(22)`)) | [`CostateHessian.lean`](Papers/arxiv_2411_01484/CostateHessian.lean) | `stageHamiltonian`, `stageCostate`, `stageFBDEGradient`, `gradient_stageReducedCost`, `gradient_reducedCost`, `scalarHamiltonian`, `scalarCostate`, `gradient_scalarReducedCost`, `stageG`, `stageL`, `stageSecondHamiltonian`, `stageBetaSeq`, `stageAlphaSeq`, `stageFBDEHessianMatrix`, `hessianMatrix_stageReducedCost_eq`, `hessianMatrix_reducedCost_eq`, `scalarSecondHamiltonian`, `scalarBetaSeq`, `scalarAlphaSeq`, `hessianMatrix_scalarReducedCost_row` |
| §III-D Implementation (Algorithm 1), §IV-A LQR Verification, & §IV-B AGV Trajectory Tracking (Eqs. `(30)–(32)`) | [`Applications.lean`](Papers/arxiv_2411_01484/Applications.lean) | `fbdeIterStep`, `fbdeIterSeq`, `fbdeIterSeq_eq_iterSeq`, `mpcStepControl`, `mpcClosedLoopTrajectory`, `lqrObjective`, `lqrAnalyticalControl`, `lqrObjective_eq_lqrFiniteCost`, `lqrObjective_eq_optimal_iff`, `posDef_hessianMatrix_lqrObjective`, `tendsto_fbdeIterSeq_lqr`, `isLittleO_fbdeIterSeq_lqr`, `lqr_paper_benchmark_convergence`, `agvVectorField`, `IsAGVContinuousSolution`, `isAGVContinuousSolution_circular`, `agvDiscreteStep`, `agvTrackingCost`, `gradient_agvTrackingCost`, `hessianMatrix_agvTrackingCost`, `posDef_hessianMatrix_agvTrackingCost`, `exists_ball_tendsto_and_isLittleO_fbdeIterSeq_agvTrackingCost`, `agv_paper_circular_tracking_convergence` |

## Reusable Mathematical Foundations

- [`PaperLib/Optimization/Control/StateRollout.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Control/StateRollout.lean):
  `Dynamics.stateRollout`, strict causality, finite-horizon trajectory uniqueness, and linear
  trajectory recovery.
- [`PaperLib/Optimization/NonlinearProgramming/SecondOrder.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/NonlinearProgramming/SecondOrder.lean):
  Coordinate Euclidean Hessian matrix `Optimization.hessianMatrix`, symmetry under $C^2$
  regularity, and Fréchet-gradient bridge `Optimization.hessianMatrix_eq_fderiv_gradient`.
- [`PaperLib/Optimization/Control/Riccati/FiniteHorizon.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Control/Riccati/FiniteHorizon.lean):
  Backward discrete Riccati iteration `Matrix.riccatiIter`, completion of squares, and optimal
  finite-horizon feedback `Matrix.lqrOptimalControl`.
