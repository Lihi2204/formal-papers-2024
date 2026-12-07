# Formalization of `arXiv:2405.11590v2` (DRFGT)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Youbang Sun, Shixiang Chen, Alfredo Garcia, and
Shahin Shahrampour**, *Retraction-Free Decentralized Non-convex Optimization with Orthogonal
Constraints* (`arXiv:2405.11590v2`), proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2405_11590`.

## Scope

- **Formalized mathematical content**: every compiled mathematical definition, assumption,
  algorithm update (`alg:distributed_update`, both standard gradient-tracking initialization
  `drfgtIter` and literal register-warm-started initialization `drfgtWarmIter`), proposition,
  theorem, corollary, and appendix lemma of `arXiv:2405.11590v2` (`root.tex` and `appendix.tex`),
  including the $O(1/\varepsilon_{\mathrm{tol}})$ global ergodic complexity bound and an explicit
  heterogeneous 3-agent decentralized PCA joint non-vacuity witness (`pcaSection5_joint_witness`).
- **Statement clarifications & boundary notes**: four statement-level discrepancies identified in
  `arXiv:2405.11590v2` (the warm-start $k = 0 \to 1$ index shift and omitted
  $\|\mathbf{y}_0 - \bar{\mathbf{y}}_0\|_{\mathrm{F}}^2$ residual in `alg:distributed_update` /
  `lem:bound_y` / `cor:sum_x` / `thm:ergodic`, the coupled inductive invariant needed for
  `prop:safe_dist`, the local basin lower bound $f(x) \ge f_{\mathcal{S}}^*$ needed for
  `lem:descent_lemma` / `lem:KL-QG` / `lem:bound_y_PL`, and the locally Lipschitz Hessian
  condition `HasLocallyLipschitzHessian` needed for `prop_L` item 1 and `lem:bound_C`) are
  documented in [Formalization Notes](#formalization-notes), illustrated by genuine-carrier
  counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2405_11590/ErrataCounterexamples.lean),
  [`ErrataBasinCounterexample.lean`](Papers/arxiv_2405_11590/ErrataBasinCounterexample.lean), and
  [`ErrataHessianCounterexample.lean`](Papers/arxiv_2405_11590/ErrataHessianCounterexample.lean), and formalized in
  repaired form.
- **Empirical sections**: experimental runtime/convergence plots in Section 5 (`fig:line_compare`,
  `fig:mnist_converge`, `fig:mnist_n`, `fig:mnist_run_time`, `mpi4py` / MNIST benchmarks) are
  empirical evaluations rather than mathematical theorems; the Section 5.1 decentralized PCA
  problem formulation (Equation (18)) is formalized as `pcaObj` and instantiated jointly
  in [`PCAWitness.lean`](Papers/arxiv_2405_11590/PCAWitness.lean).

## Module Map

Root umbrella: [`Papers/arxiv_2405_11590.lean`](Papers/arxiv_2405_11590/)

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2405_11590/Defs.lean) | Safety region $\mathrm{St}(d,r)^\epsilon$ (`eq:safe_region`), polar projection `projStiefel`, `relGrad`, `quarticPenalty`, `landingField`, `IsConnectedMixingNetwork` (`assump_net`), `HasSmoothLocalObjectives` (`assump:Lip`), `HasLocallyLipschitzHessian`, `HasLocalRiemannianPL` (`assump:PL`), `HasLocalBasinMinOn`, smooth merit function $\mathcal{L}$ (`eq:merit_def`, `ineq:gamma`), DRFGT dynamics (`alg:distributed_update`, `drfgtIter`, `drfgtWarmIter`), `safeStepSize`, and LTI matrices $\tilde{G}, M$. |
| [`MeritGeometry.lean`](Papers/arxiv_2405_11590/MeritGeometry.lean) | Compactness, singular-value bounds (`appendix.tex:4-7`), polar metric-projection distance and Procrustes inequalities (`lemma:proj_dist`, `ineq:two_distances`), and nonnegative Perron-root comparison lemmas (`lem:spectral_rad`). |
| [`NetworkMixing.lean`](Papers/arxiv_2405_11590/NetworkMixing.lean) | Stacked Kronecker identities (`eq:matrix_update`), $\sigma_W$ spectral contraction (`eq:z_bound`), connected-graph mixing certificate (`isConnectedMixingNetwork_of_pos_diag_and_edges`), gradient-tracking conservation (`netAvg_drfgtIter_y`), warm-start shift equivalence (`drfgtWarmIter_succ_toState_eq_drfgtIter`), primal consensus (`lem:bound_x`), 2D spectral stability (`thm:stable`), and cumulative LTI telescoping (`cor:sum_x`). |
| [`MeritCalculus.lean`](Papers/arxiv_2405_11590/MeritCalculus.lean) | Fréchet/gradient calculus on `Matrix (Fin d) (Fin r) ℝ`, infimal moduli (`smoothConstOn`, `jointLipConstOn`), exact gradients of $p$, $h$, and $\mathcal{L}$ (`eq:nablaL`), and landing-field orthogonality & joint Lipschitzness (`lemma:fact`). |
| [`MeritRegularity.lean`](Papers/arxiv_2405_11590/MeritRegularity.lean) | Merit smoothness on $\mathrm{St}(d,r)^\epsilon$ and landing-merit alignment $\rho\|\Lambda(x)\|_{\mathrm{F}}^2 \le \langle \Lambda(x), \nabla \mathcal{L}(x) \rangle$ (`prop_L`), Stiefel normal orthogonality (`lemma:orthogonal`), $\|\nabla \mathcal{L}(x)\|_{\mathrm{F}} \le 2\|\Lambda(x)\|_{\mathrm{F}}$ on Stiefel (`lemma:aux`), relative gradient deviation (`lem:L of gradf`), gradient ratio bound $C$ (`lem:bound_C`), and parameter bounds. |
| [`SafetyAndStability.lean`](Papers/arxiv_2405_11590/SafetyAndStability.lean) | Average tracking error (`eq:lipcont`), coupled trajectory invariant `SafeStepInvariant` and all-iteration safety (`prop:safe_dist`), tracking consensus (`lem:bound_y`, `eq:y_consensus_bound_w_yk1`), full 2D LTI stability (`thm:stable`, `eq:system`), and merit descent (`lem:decent`). |
| [`GlobalConvergence.lean`](Papers/arxiv_2405_11590/GlobalConvergence.lean) | Cumulative consensus bounds (`cor:sum_x`), global ergodic stationarity and consensus convergence for `drfgtIter` and shifted `drfgtWarmIter` with homogeneous specializations (`thm:ergodic`), and $O(1/\varepsilon_{\mathrm{tol}})$ iteration complexity (`drfgtIter_ergodic_complexity`). |
| [`MeritPL.lean`](Papers/arxiv_2405_11590/MeritPL.lean) | Pseudo-gradient domination (`lem:pseudo-grad-dominate`), Stiefel local-minimizer stationarity, reverse descent bound (`lem:descent_lemma`), and local quadratic growth (`lem:KL-QG`) via Ekeland's variational principle on $\mathrm{St}(d,r)$. |
| [`LocalLinearConvergence.lean`](Papers/arxiv_2405_11590/LocalLinearConvergence.lean) | PL merit descent (`lem:dist_V`), PL tracking consensus (`lem:bound_y_PL`), irreducibility and normalized positive Perron eigenvector of $M$, spectral-radius contraction $\rho(M) \le 1 - \alpha\rho\mu'/8$, and local linear convergence for `drfgtIter` and `drfgtWarmIter` (`thm:distributed_convergence`, `eq:step`). |
| [`PCAWitness.lean`](Papers/arxiv_2405_11590/PCAWitness.lean) | Section 5.1 decentralized PCA objective `pcaObj` (Equation (18)) and heterogeneous 3-agent joint witness `pcaSection5_joint_witness` on `St(2, 1)` verifying joint non-vacuity across safety, ergodic $O(1/\varepsilon_{\mathrm{tol}})$, and local linear convergence. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2405_11590/ErrataCounterexamples.lean) | Concrete `Matrix`/`SimpleGraph` counterexamples for warm-start heterogeneity (`warmStartHeterogeneousCounterexample`) and uncoupled single-step safety (`uncoupledSingleStepSafetyCounterexample`). |
| [`ErrataBasinCounterexample.lean`](Papers/arxiv_2405_11590/ErrataBasinCounterexample.lean) | Concrete `C³` Hénon-type counterexample (`omittedBasinMinCounterexample`) for omitted local basin minimality (`HasLocalBasinMinOn`). |
| [`ErrataHessianCounterexample.lean`](Papers/arxiv_2405_11590/ErrataHessianCounterexample.lean) | Concrete `C²` non-`C^{2,1}` counterexample (`omittedLocallyLipschitzHessianCounterexample`) for omitted locally Lipschitz Hessian (`HasLocallyLipschitzHessian`). |
| [Formalization Notes](#formalization-notes) | Mathematical discrepancy notes and Lean counterexample references for `arXiv:2405.11590v2`. |

## Verification Commands

Build and verify the formalization (scoped to this paper umbrella):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2405_11590
lake exe axioms --module Papers.arxiv_2405_11590
```

## Source & Attribution

- **Title**: *Retraction-Free Decentralized Non-convex Optimization with Orthogonal Constraints*
- **Author(s)**: Youbang Sun, Shixiang Chen, Alfredo Garcia, Shahin Shahrampour
- **Copyright**: Copyright © 2024 Youbang Sun, Shixiang Chen, Alfredo Garcia, Shahin Shahrampour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11590 (`arXiv:2405.11590v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This file documents mathematical statement discrepancies identified while formalizing
Youbang Sun, Shixiang Chen, Alfredo Garcia, and Shahin Shahrampour,
*Retraction-Free Decentralized Non-convex Optimization with Orthogonal Constraints*
(`arXiv:2405.11590v2`). Each entry cites the exact compiled location in
`arXiv:2405.11590`, records the verified Lean 4 counterexample on canonical
`Matrix` / `SimpleGraph` carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2405_11590/ErrataCounterexamples.lean),
[`ErrataBasinCounterexample.lean`](Papers/arxiv_2405_11590/ErrataBasinCounterexample.lean), and
[`ErrataHessianCounterexample.lean`](Papers/arxiv_2405_11590/ErrataHessianCounterexample.lean),
and describes the repaired statement formalized in the corresponding module.

### 1. Algorithm 1 Warm-Start and Omitted Initial Tracking Heterogeneity (`alg:distributed_update`, `lem:bound_y`, `cor:sum_x`, `thm:ergodic`)

- **Compiled source location (`arXiv:2405.11590v2`)**: `root.tex:394-419`
  (Algorithm 1, line 2: $x_{i,0} = x_0$, $y_{i,0} = 0$,
  $\Lambda_i(x_{i,0}) = 0$), `root.tex:487-498` (Lemma 4.3),
  `root.tex:560-567` (Corollary 4.6), `root.tex:573-592` (Theorem 4.7),
  and `appendix.tex:669-701, 736-825`.
- **Discrepancy**:
  1. Under the literal initialization in line 2 of Algorithm 1 ($x_{i,0} = x_0$,
     $y_{i,0} = 0$, and cached register $\Lambda_i(x_{i,0}) = 0$), iteration $k = 0$ produces
     $x_{i,1} = x_0$ and $y_{i,1} = \Lambda_i(x_0)$, so
     $\|\mathbf{y}_1 - \bar{\mathbf{y}}_1\|_{\mathrm{F}}^2 =
     \sum_{i=1}^n \|\Lambda_i(x_0) - \bar{\Lambda}(x_0)\|_{\mathrm{F}}^2$.
     Whenever local landing fields differ at $x_0$, the left-hand side of Lemma 4.3
     (`lem:bound_y`) is strictly positive at $k = 1$, whereas every term on its right-hand side
     vanishes because $\mathbf{y}_0 = \bar{\mathbf{y}}_0 = \mathbf{x}_0 - \bar{\mathbf{x}}_0 = 0$.
     Beginning from step $k = 1$, the warm-start iterates satisfy the exact index shift
     $(x_{i,k+1}, y_{i,k+1}) = (x^{\mathrm{init}}_{i,k}, y^{\mathrm{init}}_{i,k})$ relative to
     standard gradient-tracking initialization ($x_{i,0} = x_0$, $y_{i,0} = \Lambda_i(x_0)$).
  2. Even under standard initialization $y_{i,0} = \Lambda_i(x_0)$, the compiled statements of
     Corollary 4.6 (`cor:sum_x`) and Theorem 4.7 (`thm:ergodic`) omit the initial
     gradient-heterogeneity term proportional to
     $\|\mathbf{y}_0 - \bar{\mathbf{y}}_0\|_{\mathrm{F}}^2$ (which appears commented out in the
     source LaTeX at `root.tex:564, 579, 581` and `appendix.tex:690, 698, 756, 758, 775-779,
     813-820`). When $\Lambda_i(x_0)$ vary across agents while $\bar{\Lambda}(x_0) = 0$ and
     $\mathcal{L}(\bar{x}_0) - \mathcal{L}(\bar{x}_K) = 0$, both right-hand sides of `cor:sum_x`
     and `thm:ergodic` equal $0$ even though
     $\sum_{k=1}^K \|\mathbf{x}_k - \bar{\mathbf{x}}_k\|_{\mathrm{F}}^2 > 0$.
- **Verified counterexample**:
  `Papers.arxiv_2405_11590.warmStartHeterogeneousCounterexample`
  constructs a connected 2-agent mixing network ($\sigma_W = 0$), smooth local objectives
  $f_0(x) = \sin(x_{2,1})$ and $f_1(x) = -\sin(x_{2,1})$ on $\mathbb{R}^{2 \times 1}$
  ($L = 1$, $G = 1$, $\epsilon = 1/2$), and $x_0 = e_1 \in \mathrm{St}(2,1)$, proving that for
  all $\lambda > 0$, $\gamma \ge \gamma_{\mathrm{lb}}$, and $\alpha > 0$ (including every
  $0 < \alpha \le \alpha_{\mathrm{safe}}$):
  (i) literal Algorithm 1 (`drfgtWarmIter`) violates `lem:bound_y` at $k = 1$ and violates
  `cor:sum_x` and `thm:ergodic` at $K = 2$; and
  (ii) standard initialization (`drfgtIter`) violates `cor:sum_x` and `thm:ergodic` at $K = 1$
  when $\|\mathbf{y}_0 - \bar{\mathbf{y}}_0\|_{\mathrm{F}}^2$ is omitted.
- **Formalized resolution**:
  [`NetworkMixing.lean`](Papers/arxiv_2405_11590/NetworkMixing.lean) proves the exact $k \mapsto k + 1$ state
  equivalence `drfgtWarmIter_succ_toState_eq_drfgtIter`.
  [`GlobalConvergence.lean`](Papers/arxiv_2405_11590/GlobalConvergence.lean) proves both the general forms retaining
  $\|\mathbf{y}_0 - \bar{\mathbf{y}}_0\|_{\mathrm{F}}^2$ (`drfgtIter_sum_consensus_x_sq_le`,
  `drfgtIter_sum_ergodic_le`, `drfgtIter_ergodic_convergence`, `drfgtIter_ergodic_complexity`),
  their homogeneous specializations (`_of_homogeneous` when
  $\forall i\,j,\; \Lambda_i(x_0) = \Lambda_j(x_0)$), and the index-shifted counterparts for
  `drfgtWarmIter`.

### 2. Uncoupled Single-Step Hypotheses in Proposition 4.1 (`prop:safe_dist`)

- **Compiled source location (`arXiv:2405.11590v2`)**: `root.tex:442-469`
  (Proposition 4.1) and `appendix.tex:290-317, 431-434`.
- **Discrepancy**: The compiled statement of Proposition 4.1 assumes only single-step conditions
  at step $k$ ($\bar{x}_k \in \mathrm{St}(d,r)^{\epsilon/2}$,
  $\|\mathbf{x}_k - \bar{\mathbf{x}}_k\|_{\mathrm{F}} \le \epsilon/10$, and
  $0 < \alpha \le \alpha_{\mathrm{safe}}$) and asserts $\bar{x}_{k+1} \in \mathrm{St}(d,r)^{\epsilon/2}$
  and $\|\mathbf{x}_{k+1} - \bar{\mathbf{x}}_{k+1}\|_{\mathrm{F}} \le \epsilon/10$.
  However, the proof in `appendix.tex:290-317, 431-434` relies inductively on the trajectory
  tracking-consensus bound
  $\|\mathbf{y}_k - \bar{\mathbf{y}}_k\|_{\mathrm{F}} \le
  \frac{2\sqrt{n}(G + \lambda\epsilon(1+\epsilon))}{1-\sigma_W}$,
  the step-size-scaled primal consensus bound
  $\|\mathbf{x}_k - \bar{\mathbf{x}}_k\|_{\mathrm{F}} \le
  \frac{2\sqrt{n}\alpha(G + \lambda\epsilon(1+\epsilon))}{(1-\sigma_W)^2}$,
  and gradient-tracking average conservation $\bar{y}_k = \frac{1}{n}\sum_{i=1}^n \Lambda_i(x_{i,k})$.
  Without bounding $\|\mathbf{y}_k - \bar{\mathbf{y}}_k\|_{\mathrm{F}}$, a single step from exact
  consensus can violate both $\|\mathbf{x}_{k+1} - \bar{\mathbf{x}}_{k+1}\|_{\mathrm{F}} \le \epsilon/10$
  and $x_{i,k+1} \in \mathrm{St}(d,r)^\epsilon$ for every $0 < \alpha \le \alpha_{\mathrm{safe}}$.
- **Verified counterexample**:
  `Papers.arxiv_2405_11590.uncoupledSingleStepSafetyCounterexample`
  exhibits a connected 2-agent mixing network with smooth quadratic local objectives ($L = 1$,
  $G = 1$, $\epsilon = 1/2$, $\lambda = 1$) where, for all $\gamma \in \mathbb{R}$ and all
  $0 < \alpha \le \alpha_{\mathrm{safe}}$, an admissible state with $x_i = e_1 \in \mathrm{St}(2,1)$
  and $\bar{y} = \bar{\Lambda}(x)$ jumps in one step to
  $\|\mathbf{x}' - \bar{\mathbf{x}}'\|_{\mathrm{F}} = \sqrt{2} > \epsilon/10$ and
  $x'_1 \notin \mathrm{St}(2,1)^\epsilon$.
- **Formalized resolution**:
  [`SafetyAndStability.lean`](Papers/arxiv_2405_11590/SafetyAndStability.lean) packages the coupled inductive invariant
  as `SafeStepInvariant`, proves single-step preservation (`SafeStepInvariant.step`), and
  derives all-iteration safety (`drfgtIter_safe_all`, `drfgtWarmIter_safe_all`) from
  $x_{i,0} = x_0 \in \mathrm{St}(d,r)^{\epsilon/2}$.

### 3. Local Basin Minimality in Assumption 3.4 and Section 4.3 (`assump:PL`, `lem:KL-QG`, `lem:descent_lemma`, `lem:bound_y_PL`)

- **Compiled source location (`arXiv:2405.11590v2`)**: `root.tex:305-312`
  (Assumption 3.4), `root.tex:616-623` (Lemma 4.8),
  `root.tex:646-662` (Lemma 4.10), and `appendix.tex:235-266`
  (Lemma 6.10), `appendix.tex:827-850, 934-958`.
- **Discrepancy**:
  Assumption 3.4 (`assump:PL`) characterizes $\mathcal{S}$ as the set of local minimizers on
  $\mathrm{St}(d,r)$ attaining value $f_{\mathcal{S}}^*$ and assumes the absolute-value
  Riemannian Polyak–Łojasiewicz inequality
  $|f(x) - f_{\mathcal{S}}^*| \le \frac{1}{2\mu}\|\mathrm{grad}\, f(x)\|_{\mathrm{F}}^2$
  for $x \in \mathrm{St}(d,r) \cap \mathcal{D}(\mathcal{S}, 2\delta)$, without explicitly stating
  the local basin lower bound $f(x) \ge f_{\mathcal{S}}^*$ throughout
  $\mathrm{St}(d,r) \cap \mathcal{D}(\mathcal{S}, 2\delta)$. In `appendix.tex:261`, the proof of
  Lemma 6.10 (`lem:descent_lemma`) uses $z \in \mathcal{D}(\mathcal{S}, 2\delta) \implies
  \mathcal{L}_{\mathcal{S}}^* \le \mathcal{L}(z)$, and `lem:KL-QG` relies on quadratic growth
  below the local minimum value (cf. Proposition 2.2 of Rebjock and Boumal). Under only the
  literal absolute-value inequality of Assumption 3.4, a smooth objective can possess a
  lower-energy pocket $f(x) < f_{\mathcal{S}}^*$ inside $\mathrm{St}(d,r) \cap \mathcal{D}(\mathcal{S}, \delta)$
  without creating any additional local minimizers on the sphere, simultaneously invalidating
  `lem:KL-QG`, `lem:descent_lemma`, and `lem:bound_y_PL` (the statement of `lem:bound_y_PL` at
  `root.tex:646-648` also omits Assumption 3.4 even though `appendix.tex:939` invokes
  `lem:descent_lemma` and $f_{\mathcal{S}}^*$).
- **Verified counterexample**:
  `Papers.arxiv_2405_11590.omittedBasinMinCounterexample` in
  [`ErrataBasinCounterexample.lean`](Papers/arxiv_2405_11590/ErrataBasinCounterexample.lean)
  constructs a compactly supported $C^3$ objective on $\mathbb{R}^{3 \times 1}$ (induced on
  $\mathrm{St}(3,1)$ by a Hénon-type polynomial coordinate transformation) satisfying
  `HasSmoothLocalObjectives` ($\epsilon = 1/4$) and `HasLocalRiemannianPL` around
  $\mathcal{S} = \{\pm e_3\}$ with $f_{\mathcal{S}}^* = 0$ and $\delta = 3/8000$, yet taking value
  $\mathcal{L}(x_{\mathrm{bad}}) = f(x_{\mathrm{bad}}) = -36 < 0$ at a point
  $x_{\mathrm{bad}} \in \mathrm{St}(3,1) \cap \mathcal{D}(\mathcal{S}, \delta)$ where
  $\Lambda(x_{\mathrm{bad}}) \ne 0$. This simultaneously refutes `lem:KL-QG`,
  `lem:descent_lemma`, and `lem:bound_y_PL` for all $\lambda > 0$, $\gamma \ge \gamma_{\mathrm{lb}}$,
  and $\alpha > 0$.
- **Formalized resolution**:
  [`Defs.lean`](Papers/arxiv_2405_11590/Defs.lean) defines `HasLocalBasinMinOn δ fStar S (globalObj f)` requiring
  $f_{\mathcal{S}}^* \le f(x)$ on $\mathrm{St}(d,r) \cap \mathcal{D}(\mathcal{S}, 2\delta)$.
  Under `HasSmoothLocalObjectives`, `HasLocalRiemannianPL`, and `HasLocalBasinMinOn`,
  [`MeritPL.lean`](Papers/arxiv_2405_11590/MeritPL.lean) and
  [`LocalLinearConvergence.lean`](Papers/arxiv_2405_11590/LocalLinearConvergence.lean) prove `lem:descent_lemma`,
  `lem:KL-QG`, `lem:dist_V`, `lem:bound_y_PL`, and `thm:distributed_convergence` cleanly under
  standard Lean axioms.

### 4. Locally Lipschitz Hessian in Assumption 3.3 and Proposition 3.5 (`assump:Lip`, `prop_L`, `lem:bound_C`)

- **Compiled source location (`arXiv:2405.11590v2`)**: `root.tex:293-302`
  (Assumption 3.3 and line 302: *"We further assume that $f$ is $C^2$-smooth."*),
  `root.tex:352-356` (Proposition 3.5, item 1), and `appendix.tex:195-230` (Lemma 6.9).
- **Discrepancy**: The compiled statement of Assumption 3.3 assumes only that each $f_i$ has
  $L$-Lipschitz gradient, relative gradients are bounded by $G$ on $\mathrm{St}(d,r)^\epsilon$,
  and $f$ is $C^2$-smooth. Proposition 3.5 item 1 (`prop_L`) then claims that both $f + h$ and
  $\mathcal{L}(x) = f(x) + h(x) + \gamma p(x)$ are Lipschitz smooth on $\mathrm{St}(d,r)^\epsilon$.
  However, the gradient of $h(x) = -\frac{1}{2}\langle \mathrm{sym}(x^\top \nabla f(x)),
  x^\top x - I_r\rangle$ contains the second-order term
  $-\frac{1}{2} D(\nabla f)(x)\,[x(x^\top x - I_r)]$ (`eq:nablaL` / `gradient_meritAux`).
  On a $C^2$ objective whose Hessian $x \mapsto D(\nabla f)(x)$ is continuous on the compact
  closure of $\mathrm{St}(d,r)^\epsilon$ without being locally Lipschitz ($C^{2,1}$), the
  resulting Hessian term can fail to be Lipschitz continuous on $\mathrm{St}(d,r)^\epsilon$,
  preventing any finite smoothness modulus $L_{f+h}$ or $L_{\mathcal{L}}$ (and invalidating the
  finite constant $L'$ in `lem:bound_C`).
- **Verified counterexample**:
  `Papers.arxiv_2405_11590.omittedLocallyLipschitzHessianCounterexample` in
  [`ErrataHessianCounterexample.lean`](Papers/arxiv_2405_11590/ErrataHessianCounterexample.lean) constructs a global $C^2$
  objective on $\mathbb{R}^{1 \times 1}$ ($d = r = 1$, $n = 2$, $\epsilon = 1/2$, $L = 1$,
  $G = 0$) whose second derivative behaves as $\min(1, \sqrt{|x - 4/5|})$ near
  $x_0 = 4/5 \in \mathrm{St}(1,1)^{1/2}$. It satisfies `IsConnectedMixingNetwork` and
  `HasSmoothLocalObjectives 1 0 (1 / 2) f`, violates `HasLocallyLipschitzHessian (globalObj f)`,
  and fails `IsSmoothOnWith K (safetyRegion 1 1 (1 / 2))` for both $f + h$ and $\mathcal{L}$ for
  all $\gamma \in \mathbb{R}$ and all $K \in \mathbb{R}$.
- **Formalized resolution**:
  [`Defs.lean`](Papers/arxiv_2405_11590/Defs.lean) defines `HasLocallyLipschitzHessian (globalObj f)` (requiring
  `ContDiff ℝ 2 g`, `Differentiable ℝ (gradient g)`, and bounded-set Lipschitz continuity of the
  Hessian $x \mapsto D(\nabla g)(x)$). With this hypothesis,
  [`MeritRegularity.lean`](Papers/arxiv_2405_11590/MeritRegularity.lean) proves smoothness of $f + h$
  (`auxSmoothConst_isSmoothOnWith`) and $\mathcal{L}$ (`meritFunc_isSmoothOnWith`,
  `meritSmoothConst_le`) as well as `lem:bound_C` (`norm_gradient_meritFunc_le_meritGradRatio`),
  propagating cleanly to global and local linear convergence.
