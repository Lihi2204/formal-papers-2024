# RAMDA and Inexact ProxGen (`arXiv:2403.14398v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the algorithms and theoretical results in *Regularized Adaptive Momentum Dual Averaging with an Efficient Inexact Subproblem Solver for Training Structured Neural Network* (`arXiv:2403.14398v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All discrepancies below occur in the compiled LaTeX source (`ramda.tex`, `arXiv:2403.14398v2`) and are minor, repairable slips: every sound definition, theorem, and downstream claim is proved faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using the sharp amended hypotheses/algorithms, and each algebraic/algorithmic slip is accompanied by an explicit counterexample theorem under standard Lean axioms where applicable.

---

### 1. Algorithm 1 (RAMDA) Subproblem Tolerance Scaling (`ramda.tex:547–549`)

- **Source statement**: Algorithm 1 (`ramda.tex:547–549`) instructs to compute $\hat W^t$ in Eq. (4) by `PG`$(W^{t-1}, W^0, \alpha_t^{-1} V^t, \alpha_t^{-1} P^t, \alpha_t \theta_t, T_2, \epsilon_t)$, passing the unscaled tolerance $\epsilon_t$ (rather than $\epsilon_t / \alpha_t$) to `PG` running on the normalized objective $\bar Q_t = \alpha_t^{-1} Q_t$.
- **Why discrepant**: `PG` verifies Eq. (7) on its input objective $\bar Q_t$: $\min_{s \in \partial \bar Q_t(\hat W^t)} \|s\| \le \hat \epsilon$. Multiplying by $\alpha_t > 0$ gives $\min_{s \in \partial Q_t(\hat W^t)} \|s\| \le \alpha_t \hat \epsilon$. Passing $\hat \epsilon = \epsilon_t$ when $\alpha_t > 1$ only guarantees $\alpha_t \epsilon_t$-inexactness on $Q_t$, violating Eq. (7) for $Q_t$ at precision $\epsilon_t$.
- **Counterexample theorem**: `Papers.arxiv_2403_14398.alg_ramda_unscaled_tol_counterexample` (`Papers/arxiv_2403_14398/NuclearNormAndWitnesses.lean`) constructs a concrete 2D instance ($\alpha = 2$, $p = (2, 4)$, $\psi = 0$, $W_{\mathrm{prev}} = (1, 0)$, $\epsilon_{\mathrm{tol}} = 1/2$, $T_2 = 1$) where the unscaled call satisfies `SatisfiesInexactSubproblem` for `ramdaScaledSubproblemObj` at $1/2$ yet violates `SatisfiesInexactSubproblem` for `ramdaSubproblemObj` at $1/2$ (unique subgradient norm $1 > 1/2$), while the repaired call with $\epsilon_{\mathrm{tol}} / \alpha$ and $T_2 = 2$ succeeds.
- **Repair in formalization**: `pgSolverRun_convex_ramda_satisfies` and `pgSolverRun_nonconvex_ramda_satisfies` (`SubproblemSolver.lean`) invoke `pgSolverRun` on `ramdaScaledSubproblemObj` with scaled tolerance `εTol / α` (matching the proof at `ramda.tex:1144–1146` and `satisfiesInexactSubproblem_ramda_of_scaled`).

### 2. Algorithm 3 (ProxGen) Subproblem Step-Size Scaling (`ramda.tex:1526–1531`)

- **Source statement**: Algorithm 3 (`ramda.tex:1526–1531`) sets $\theta_t \leftarrow 1 / \|P^t\|_2$ (`ramda.tex:1526`) and then invokes `PG`$(W^t, W^t, m_t, \eta_t^{-1} P^t, \theta_t, T_2, \epsilon_t)$ (`ramda.tex:1530–1531`).
- **Why discrepant**: The smooth part passed to `PG` has preconditioner $\eta_t^{-1} P^t$ and Lipschitz constant $L_{\mathrm{sub}} = \|\eta_t^{-1} P^t\|_2 = \eta_t^{-1} \|P^t\|_2$, not $\|P^t\|_2$. Under `(C-5)` ($\eta_t \le \delta / (3 L)$), $\eta_t$ can be strictly less than $1$ (e.g. $\delta = 1, L = 1, \eta_t = 1/3$ or $1/6$), so $\theta_t = 1 / \|P^t\|_2$ exceeds $1 / L_{\mathrm{sub}}$ (and $1 / (2 L_{\mathrm{sub}})$), causing the `PG` iterates to oscillate and strictly increase the subproblem objective $\hat Q_t$ above $\hat Q_t(W^{t-1})$ at every step $j \ge 1$.
- **Counterexample theorems**: `Papers.arxiv_2403_14398.alg_proxGen_unscaled_theta_counterexample_convex` and `Papers.arxiv_2403_14398.alg_proxGen_unscaled_theta_counterexample_nonconvex` (`NuclearNormAndWitnesses.lean`) prove exact closed-form divergence $Z^j = \frac{(-2)^j - 1}{3} m$ (resp. $\frac{(-2)^j - 1}{6} m$) with strictly increasing subproblem values $\hat Q(Z^j) - \hat Q(W_{\mathrm{prev}}) = \frac{4^j - 1}{6} > 0$ (resp. $\frac{4^j - 1}{12} > 0$) for all $j \ge 1$, giving a counterexample to `SatisfiesInexactSubproblem` for every $T_2 \ge 1$ and $\epsilon_{\mathrm{tol}} \in \mathbb{R}$.
- **Repair in formalization**: `pgSolverRun_convex_proxGen_satisfies` and `pgSolverRun_nonconvex_proxGen_satisfies` (`SubproblemSolver.lean`) pass $\theta = 1 / \text{ramdaMaxDiag}(\eta^{-1} \cdot p) = \eta / \|P^t\|_2$ (matching `ramda.tex:1172, 1190` where $\theta_t = 1/L$ for $L = \|\nabla f_t\|_{\mathrm{Lip}}$).
- **Note on outer-loop indexing (`ramda.tex:1516–1532`)**: Algorithm 3 iterates $t = 1, \dots, T$, computing $G^t \leftarrow \nabla f_{\xi_t}(W^{t-1})$ (`1520`) and then writing $W^{t+1}$ from `PG`$(W^t, W^t, \dots)$ (`1528–1531`), whereas Eq. (6) (`ramda.tex:564–568`) and Appendix D.2 (`ramda.tex:1589–1631`) update $W^t$ from $W^{t-1}$ and return $W^T$. Our 0-indexed trajectory specification `IsProxGenTrajectory` (`Defs.lean`) aligns `G t` and `W (t + 1)` from `W t`.

### 3. Appendix D.2 Step-Sum Coefficient & Unstated Monotonicity (`ramda.tex:1655–1667`)

- **Source statement**: In Appendix D.2 (`ramda.tex:1655–1667`), the proof applies Young's inequality with parameter $L/2$ to $\langle \rho_t g_t, W^t - W^{t-1} \rangle$ (`1655`), accumulating $L \|W^t - W^{t-1}\|^2$ on the right-hand side (`1659`), and then sums over $t = 1, \dots, T$ *"utilizing the assumption that the step sizes are non-increasing"* (`1662–1663`) to write
  $$\left(\frac{\delta}{2 \eta_0} - \frac{3}{2} L\right) \sum_{t=1}^T \|W^t - W^{t-1}\|^2 \le \Delta + C_1 + \frac{1}{2L} \sum_{t=1}^T \|g_t - \nabla f(W^{t-1})\|^2$$
  (`ramda.tex:1665–1666`), dividing by $\delta / (2 \eta_0) - (3/2) L$ to obtain Eq. (38) (`1675`).
- **Why discrepant**:
  1. Condition `(C-5)` (Eq. (31), `ramda.tex:1563`) only assumes $\eta_t \le \delta / (3 L)$ for all $t$, without requiring $\{\eta_t\}$ to be non-increasing.
  2. Even if $\{\eta_t\}$ is constant at the `(C-5)` boundary $\eta_0 = \delta / (3 L)$, the coefficient $\delta / (2 \eta_0) - (3/2) L$ equals $0$ identically, so division is invalid.
- **Counterexample theorem**: `Papers.arxiv_2403_14398.proxGen_young_threeHalves_boundary_counterexample` (`ProxGenConvergence.lean`) proves both $\delta / (2(\delta / (3 L))) - (3/2) L = 0$ for all $\delta, L > 0$ and the existence of `(C-5)`-admissible increasing schedules violating $\delta / (2 \eta_1) - (3/2) L \ge \delta / (2 \eta_0) - (3/2) L$.
- **Repair in formalization**: `proxGen_step_sq_le_of_inexact` and `ae_sum_norm_step_sq_le` (`ProxGenConvergence.lean`) bound $\langle \rho_t g_t, W^t - W^{t-1} \rangle \le \rho_t D G$ directly via `(C-3)` (avoiding the extra $(L/2)\|W^t - W^{t-1}\|^2$ term), yielding LHS coefficient $\delta / (2 \eta_t) - L \ge L / 2 > 0$ for every `(C-5)` step-size sequence $\{\eta_t\}$ without requiring monotonicity or strict inequality $\eta_t < \delta / (3 L)$.

### 4. Condition `(C-1)` Positivity vs. `(C-5)` (`ramda.tex:1541–1542, 1563`)

- **Source statement**: Condition `(C-1)` (`ramda.tex:1541–1542`) states *"for some $L \ge 0$"*, whereas `(C-5)` (Eq. (31), `ramda.tex:1563`) writes $\eta_t \le \delta / (3 L)$ and Appendix D.2 (`ramda.tex:1655, 1671`) divides by $2L$.
- **Repair in formalization**: `ProxGenSmoothLowerBounded` (`Defs.lean`) requires `L_pos : 0 < L` (noting that any $0$-Lipschitz smooth function also satisfies `HasLipschitzGrad L` for any $L > 0$).

### 5. Algorithm 2 and Appendix B (Theorem 1) Proof Slips (`ramda.tex:633, 1138, 1174–1197`)

- **Algorithm 2 missing step size (`ramda.tex:633`)**: Line 3 writes $Z^j \leftarrow \operatorname{prox}_{\psi}(Z^{j-1} - \theta (V + P(Z^{j-1} - W^0)))$, omitting the step size $\theta$ on $\operatorname{prox}_{\theta \psi}$. The proof at `ramda.tex:1153` correctly minimizes $\langle \nabla f_t(Z^j), Z - Z^j \rangle + \frac{1}{2 \theta_t} \|Z - Z^j\|^2 + \psi(Z)$, i.e., $\operatorname{prox}_{\theta_t \psi}$. Our `pgSolverIter` (`Defs.lean`) uses `TauCeti.proxGradIter` with `θEff`. Also line `595` writes $\partial Q_t(W^{t+1})$ instead of $\partial Q_t(\hat W^t)$.
- **Appendix B restatement rate (`ramda.tex:1138`)**: The restated Theorem 1 in Appendix B writes "$O(\epsilon_t^{-1})$ when $\psi$ is convex", contradicting the main-text Theorem 1 (`ramda.tex:670`, $O(\log(\epsilon_t^{-1}))$) and its own proof (`ramda.tex:1187`, $O(\log \epsilon_t^{-1})$). We prove the sharp $O(\log(\epsilon_t^{-1}))$ rate (`pgSolverRun_convex_satisfiesInexactSubproblem`, `SubproblemSolver.lean`).
- **Appendix B strong-convexity modulus (`ramda.tex:1174, 1183`)**: The proof states *"$\bar Q$ is $\epsilon$-strongly convex"* (`1174`) and writes $(1 - \epsilon / L)^j$ (`1183`) for $\bar Q_t = Q_t / \alpha_t$, whereas $P^t \succeq \epsilon I$ gives $\alpha_t^{-1} P^t \succeq (\epsilon / \alpha_t) I$, so $\bar Q_t$ is $(\epsilon / \alpha_t)$-strongly convex (and when $\alpha_t > 1$, $\epsilon$ can exceed $L = \|\alpha_t^{-1} P^t\|_2$, making $1 - \epsilon / L < 0$).
- **Appendix B missing exponent (`ramda.tex:1179`, Eq. (10))**: Writes $\frac{L}{2} \|Z^{j+1} - Z^j\| \le \bar Q_t(Z^j) - \bar Q_t(Z^{j+1})$, omitting the square exponent `$^2$` on $\|Z^{j+1} - Z^j\|$.
- **Counterexample theorem**: `Papers.arxiv_2403_14398.appB_strong_convexity_and_unsquared_step_counterexamples` (`NuclearNormAndWitnesses.lean`) refutes both the unscaled $\epsilon$-strong convexity inequality / $(1 - \epsilon / L)$ factor at $\alpha = 2, \epsilon = 1$ and the unsquared `(L/2) ‖Z¹ - Z⁰‖` descent bound at `z₀ = ![1/2, 0]`, while our proof (`pgSolverIter_convex_step_norm_sq_le` + `pgSolverIter_convex_contraction`, `SubproblemSolver.lean`) avoids Eq. (10) and uses the exact scaled modulus $\mu = \epsilon / \alpha_t$.
- **Appendix B dummy index (`ramda.tex:1193, 1197`)**: Eq. (12) writes $\min_{k=0,1,\dots,j} \|Z^{j+1} - Z^j\|$ with dummy index $k$ instead of $\|Z^{k+1} - Z^k\|$, and `1197` writes $\bar Q_t(W^t)$ instead of $\bar Q_t(Z^0)$; our `pgSolverRun_nonconvex_satisfiesInexactSubproblem` (`SubproblemSolver.lean`) uses the true minimum over step differences via `Optimization.exists_mem_innerLimitingSubdiff_proxGradIter`.

### 6. Minor Equations & Redundant Theorem Hypotheses (`ramda.tex:686–687, 755, 1265`)

- **Eq. (16) (`ramda.tex:1265`)**: The display for $U^t / \alpha_t$ writes $s_t \nabla f_{\xi_t}(W^{t-1}) / \alpha_t$, omitting the Hadamard product factor $\circ \nabla f_{\xi_t}(W^{t-1})$ present in Eq. (2) (`ramda.tex:483`).
- **Theorem 2 (`ramda.tex:686–687`)**: Assumes $\mathcal{Z} \coloneqq \{W \mid 0 \in \partial F(W)\}$ is nonempty; this hypothesis is redundant because Theorem 2 proves $\bar W \in \mathcal{Z}$ directly (`ramda_stationarySet_nonempty`, `StationaryAndManifold.lean`).
- **Theorem 3 (`ramda.tex:755`)**: Repeats outer semicontinuity of $\partial \psi$ at $\bar W$ after Theorem 2's conditions; `ramda_active_manifold_identification` (`StationaryAndManifold.lean`) omits this redundant local hypothesis directly from the manifold-identification step (`ae_tendsto_infDist_compositeObjective_zero` and `ae_mem_manifold_of_ramdaConvergentEvent`).

## Source & Attribution

- **Title**: *Regularized Adaptive Momentum Dual Averaging with an Efficient Inexact Subproblem Solver for Training Structured Neural Network*
- **Author(s)**: Zih-Syuan Huang, Ching-pei Lee
- **Copyright**: Copyright © 2024 Zih-Syuan Huang, Ching-pei Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14398 (`arXiv:2403.14398v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable compiled algorithmic definition, variational criterion, intermediate lemma, theorem, and Appendix E analytical formula in `ramda.tex` (`arXiv:2403.14398v2`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with formalization repairs and counterexample theorems under standard Lean axioms documented in `## Formalization Notes`:

- **Algorithms 1–3 and Problem (1)** (`Defs.lean`): expected composite objective `compositeObjective`, stationary point set `stationarySet`, RAMDA dual-averaging accumulators (`ramdaGradAccum`, `ramdaSqAccum`, `hadamardSq` backed by `Optimization.hadamardProd`), cubic-root diagonal preconditioner `ramdaPrecond`, momentum averaging `ramdaMomentumStep`, subproblem inexactness criterion `SatisfiesInexactSubproblem`, proximal-gradient subproblem solver `pgSolverIter` / `pgSolverRun`, ProxGen momentum `proxGenMomentum`, conditions `(C-1)`–`(C-5)`, partial smoothness / prox-regularity bridges, and Appendix E constant-rank manifold `fixedRankManifold` (paired with `Matrix.singularValueThreshold`).
- **Subproblem solver complexity** (`SubproblemSolver.lean`): $O(\log(\varepsilon_t^{-1}))$ convex and $O(\varepsilon_t^{-2})$ nonconvex iteration complexity of `pgSolverRun` for both the RAMDA subproblem (with repaired tolerance `εTol / α`) and the ProxGen subproblem (with repaired step size `θ = 1 / ramdaMaxDiag (η⁻¹ • p)`).
- **Nuclear-norm proximal operator, witnesses & counterexamples** (`NuclearNormAndWitnesses.lean`): Appendix E nuclear-norm proximal optimality `isMinOn_nuclearNorm_prox_iff_eq_singularValueThreshold` and rank formula `rank_singularValueThreshold` via `Matrix.singularValueThreshold`, 2D witnesses (`convexSubproblem_fin_two_witness`, `nonconvexSubproblem_fin_two_witness`, `singularValueThreshold_fin_two_witness`), and counterexamples (`alg_proxGen_unscaled_theta_counterexample_convex`, `alg_proxGen_unscaled_theta_counterexample_nonconvex`, `alg_ramda_unscaled_tol_counterexample`, `appB_strong_convexity_and_unsquared_step_counterexamples`).
- **RAMDA stationarity and active manifold identification** (`StationaryAndManifold.lean`): samplewise-to-expectation Lipschitz-gradient transfer `hasLipschitzGrad_expectedLoss`, dual-averaging variance reduction via Ruszczyński tracking, almost-sure preconditioner normalization decay, conditional almost-sure stationarity `ramda_stationary_of_convergent_event` (plus primal iterate convergence and drift-rate-free variant `ramda_stationary_without_drift_rate`), and finite-iteration active manifold identification `ramda_active_manifold_identification`.
- **Inexact ProxGen nonconvex convergence** (`ProxGenConvergence.lean`): momentum norm bound `norm_proxGenMomentum_le`, core descent `proxGen_core_descent`, telescoping displacement bound `ae_sum_norm_step_sq_le` (covering the full `(C-5)` step-size interval $0 < \eta_t \le \delta / (3 L)$ without monotonicity assumptions on $\eta_t$, with counterexample `proxGen_young_threeHalves_boundary_counterexample`), explicit closed-form constants `proxGenConstQ1`, `proxGenConstQ2`, `proxGenConstQ3`, and the $O(1/T) + \frac{1}{T}\sum_{t} b_t^{-1}$ expected squared subgradient distance rate `proxGen_convergence_rate` (explicit `AEStronglyMeasurable` guard `hmeas`), alongside unconditional outer-Lebesgue `proxGen_convergence_rate_lintegral`, outer-semicontinuous Bochner `proxGen_convergence_rate_of_isOuterSemicontinuousOn`, and uniform-index `proxGen_convergence_rate_uniform_index`.

Empirical benchmark experiments and training curves (`ramda.tex` Sections 5 and Appendices A, C, D, including training runs on ImageNet/WikiText-103/LJSpeech/FashionMNIST/CIFAR datasets) are outside mathematical theorem formalization scope.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_14398.lean` | Umbrella module importing and re-exporting all paper modules |
| `Papers/arxiv_2403_14398/Defs.lean` | Problem (1), RAMDA, ProxGen, PG solver, variational bridges, and nuclear-norm carriers |
| `Papers/arxiv_2403_14398/SubproblemSolver.lean` | Convex $O(\log(\varepsilon_t^{-1}))$ and nonconvex $O(\varepsilon_t^{-2})$ PG solver rates |
| `Papers/arxiv_2403_14398/NuclearNormAndWitnesses.lean` | Appendix E nuclear-norm prox & rank, counterexamples, and 2D witnesses |
| `Papers/arxiv_2403_14398/StationaryAndManifold.lean` | Expectation smoothness, Ruszczyński dual-averaging tracking, conditional stationarity, active manifold identification, and 2D witness |
| `Papers/arxiv_2403_14398/ProxGenConvergence.lean` | Momentum norm bound, descent and step-sum inequalities, $1/T$ expected subgradient distance rate, Appendix D.2 counterexample, and 2D witness |
| `## Formalization Notes` | Formalization notes, repairs, and counterexample theorems |

## Verification

- Verified under Lean `v4.36.0` (`module` system) with full compilation, linter checks, module-system hygiene checks, and axiom audits.
- All declarations lie strictly inside `namespace Papers.arxiv_2403_14398` and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
