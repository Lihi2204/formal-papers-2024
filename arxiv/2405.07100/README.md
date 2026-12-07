# Analysis of Decentralized Stochastic Successive Convex Approximation for Composite Non-Convex Problems (`arXiv:2405.07100v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> Basil M. Idrees, Shivangi Dubey Sharma, and Ketan Rajawat, *"Analysis of Decentralized Stochastic Successive Convex Approximation for composite non-convex problems"*, `arXiv:2405.07100v2`.

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing:

> Basil M. Idrees, Shivangi Dubey Sharma, and Ketan Rajawat, *"Analysis of Decentralized Stochastic Successive Convex Approximation for composite non-convex problems"*, `arXiv:2405.07100v2`.

Each item below cites the exact compiled location in `arXiv:2405.07100v2`, states the amended formulation proved under standard Lean axioms in `Papers/arxiv_2405_07100/`, and references a self-contained counterexample proved in `Papers/arxiv_2405_07100/ErrataCounterexamples.lean` on genuine problem instances satisfying all standing assumptions of the paper.

---

### 1. Closed vs. Open Constraint Set in $(\mathcal{P}_c)$ and the Local Surrogate Subproblem

- **Source location (`arXiv:2405.07100v2`)**: Section II-A, equation $(\mathcal{P}_c)$, and Section II-B, local surrogate minimization (1), compared against $(\mathcal{P})$ in Section I and the initialization in Section II-B.
- **Note**: Problem $(\mathcal{P})$ specifies the closed convex constraint $g(\mathbf{x}) \le 0$, and Section II-B initializes all nodes at a feasible point $\bar{\mathbf{x}}^1 \in \mathcal{X}$ satisfying $g(\bar{\mathbf{x}}^1) \le 0$ (consistent with the compact constraint $|x| \le 2.25$ in Section IV), whereas equation $(\mathcal{P}_c)$ writes the strict sublevel set $\mathcal{X} = \{\mathbf{x} \in \mathbb{R}^d \mid g(\mathbf{x}) < 0\}$. Over an open sublevel set $\{g < 0\}$, the local surrogate subproblem $\arg\min_{\mathbf{x}_i \in \mathcal{X}}$ in (1) need not attain a minimum even when the objective is strongly convex and $\{g < 0\}$ is nonempty.
- **Formalization**: `feasibleSet g := {x | g x ≤ 0}` in `Papers/arxiv_2405_07100/Network.lean`, for which closedness and convexity yield existence and uniqueness of the constrained minimizer `argminOn` for every strongly convex surrogate subproblem (`existsUnique_isMinOn_of_strongConvexOn` in `Papers/arxiv_2405_07100/Defs.lean`). The strict set `strictFeasibleSet g := {x | g x < 0}` is also defined for direct comparison.
- **Counterexample in Lean**: `Papers.arxiv_2405_07100.strictFeasibleSet_subproblem_no_min` (`Papers/arxiv_2405_07100/ErrataCounterexamples.lean`) shows that for the $2$-strongly convex objective $\Phi(x) = x_0^2$ and convex linear constraint $g(x) = x_0$ on $\mathbb{R}^1$, `strictFeasibleSet g = (-\infty, 0)` is nonempty and has no minimizer of $\Phi$, whereas `feasibleSet g = (-\infty, 0]` attains its unique minimum at $0$.

---

### 2. Equality / Unsquared Display Formula vs. Squared Mean-Squared Smoothness in Assumption A4

- **Source location (`arXiv:2405.07100v2`)**: Assumption A4 (Section II-C), compared against its prose heading *"Mean Squared Smoothness(MSS)"* and its invocation in Appendix B (proof of Lemma 4).
- **Note**: Assumption A4 is titled *"Mean Squared Smoothness(MSS)"* and is invoked in Appendix B as the second-moment bound $\mathbb{E}\|\nabla f_i(\mathbf{x}_i^t, \xi_i^t) - \nabla f_i(\mathbf{x}_i^{t-1}, \xi_i^t)\|^2 \le L^2 \mathbb{E}\|\mathbf{x}_i^t - \mathbf{x}_i^{t-1}\|^2$, whereas the displayed formula in Assumption A4 prints the unsquared equality $\mathbb{E}\|\nabla f_i(\mathbf{x}^t, \xi^t) - \nabla f_i(\mathbf{y}^t, \xi^t)\| = L \mathbb{E}\|\mathbf{x}^t - \mathbf{y}^t\|$. The literal equality fails whenever the Lipschitz bound is non-tight, and even the unsquared $L^1$ inequality $\mathbb{E}\|\nabla f_i(\mathbf{x}, \xi) - \nabla f_i(\mathbf{y}, \xi)\| \le L \|\mathbf{x} - \mathbf{y}\|$ does not imply the squared second-moment inequality required in Lemma 3 (equations (15)–(16)) and Lemma 4 (Appendix B).
- **Formalization**: `IsMeanSquaredSmooth L gradF ν` (`Papers/arxiv_2405_07100/StochasticOracle.lean`) formalizes squared mean-squared smoothness $\int \|\nabla f_i(\mathbf{x}, \xi) - \nabla f_i(\mathbf{y}, \xi)\|^2 \, d\nu_i(\xi) \le L^2 \|\mathbf{x} - \mathbf{y}\|^2$, which holds for every samplewise $L$-smooth stochastic cost (`IsSamplewiseSmooth.isMeanSquaredSmooth`) and implies $L$-smoothness of $u_i$ and $u$ via `TauCeti.HasLipschitzGrad` (`IsMeanSquaredSmooth.hasLipschitzGrad_gradU`, `hasLipschitzGrad_globalSmooth`).
- **Counterexample in Lean**: `Papers.arxiv_2405_07100.erratum_assm4_display_counterexample` (`Papers/arxiv_2405_07100/ErrataCounterexamples.lean`) proves both that a deterministic $1$-smooth quadratic $f_0(x, \xi) = \frac{1}{4}\|x\|^2$ satisfies `IsSamplewiseSmooth 1` and `IsMeanSquaredSmooth 1` while strictly violating the displayed equality at $(e_0, 0)$, and that the random linear gradient $\nabla f_0(x, \xi) = \xi x$ under $\frac{1}{4}\delta_4 + \frac{3}{4}\delta_0$ satisfies the unsquared $L^1$ bound with $L = 1$ while violating `IsMeanSquaredSmooth 1` ($\mathbb{E}[\xi^2] = 4 > 1$).

---

### 3. Algebraic Largest Eigenvalue $\lambda_{\mathbf{W}}$ vs. Spectral Norm $\rho_{\mathbf{W}}$ in Consensus Contraction

- **Source location (`arXiv:2405.07100v2`)**: Lemma 1, equation (14a), and Assumption A7 (Section II-C).
- **Note**: Lemma 1, equation (14a), states
  $$\left\|\underline{\mathbf{W}}\mathbf{x} - \frac{1}{n}(\mathbf{1}_n \mathbf{1}_n^\mathsf{T} \otimes \mathbf{I}_d)\mathbf{x}\right\| \le \lambda_{\mathbf{W}} \left\|\mathbf{x} - \frac{1}{n}(\mathbf{1}_n \mathbf{1}_n^\mathsf{T} \otimes \mathbf{I}_d)\mathbf{x}\right\|$$
  with $\lambda_{\mathbf{W}} := \lambda_{\max}\!\bigl(\mathbf{W} - \frac{1}{n}\mathbf{1}\mathbf{1}^\mathsf{T}\bigr)$. Assumption A7 allows symmetric doubly stochastic positive-diagonal communication matrices $\mathbf{W}$ whose eigenvalues on $\mathbf{1}^\perp$ are negative. In that regime, $\mathbf{W} - \frac{1}{n}\mathbf{1}\mathbf{1}^\mathsf{T}$ has eigenvalue $0$ on $\mathrm{span}(\mathbf{1})$ and negative eigenvalues on $\mathbf{1}^\perp$, so $\lambda_{\max}\!\bigl(\mathbf{W} - \frac{1}{n}\mathbf{1}\mathbf{1}^\mathsf{T}\bigr) = 0$ while disagreement vectors contract only by the spectral norm $\rho_{\mathbf{W}} = \bigl\|\mathbf{W} - \frac{1}{n}\mathbf{1}\mathbf{1}^\mathsf{T}\bigr\|_2 > 0$.
- **Formalization**: Consensus contraction (`norm_kronIdMap_sub_consensusLift_le` in `Papers/arxiv_2405_07100/Network.lean`, `basic_decentralized_result_1` in `Papers/arxiv_2405_07100/Contraction.lean`) and all downstream recursions and complexity bounds use the operator norm `rhoW W := ‖Matrix.kronIdCLM (E := ℝ) (W - Matrix.completeConsensus (Fin n))‖`, which satisfies `rhoW W < 1` under Assumption A7 (`rhoW_lt_one`) and coincides with `lamWMax W` whenever $\mathbf{W} - \frac{1}{n}\mathbf{1}\mathbf{1}^\mathsf{T}$ is positive semidefinite (`rhoW_eq_lamWMax_of_posSemidef`).
- **Counterexample in Lean**: `Papers.arxiv_2405_07100.erratum_lamWMax_counterexample` (`Papers/arxiv_2405_07100/ErrataCounterexamples.lean`) exhibits the $2$-node complete graph $K_2$ with $W_{00} = W_{11} = 1/4$ and $W_{01} = W_{10} = 3/4$: `IsCommunicationNetwork` holds, `lamWMax W = 0`, `rhoW W = 1/2`, and the disagreement vector $x = (1, -1)$ satisfies $\lambda_{\mathbf{W}} \|x - \bar{x}\mathbf{1}\| = 0 < \|Wx - \bar{x}\mathbf{1}\|$.

---

### 4. Missing $1/n$ Normalization Factor on $\sum_{i=1}^n \nabla u_i(\bar{\mathbf{x}}^t)$ in Lemma 1 (14b)

- **Source location (`arXiv:2405.07100v2`)**: Lemma 1, equation (14b), compared against the definition $u(\mathbf{x}) = \frac{1}{n}\sum_{i=1}^n u_i(\mathbf{x})$ in $(\mathcal{P})$ and the invocation in the proof of Theorem 1.
- **Note**: Equation (14b) prints
  $$\left\|\sum_{i=1}^n \nabla u_i(\bar{\mathbf{x}}^t) - \frac{1}{n}(\mathbf{1}_n^\mathsf{T} \otimes \mathbf{I}_d)\boldsymbol{\nu}(\mathbf{x}^t)\right\|^2 \le \frac{L^2}{n}\left\|\mathbf{x}^t - \frac{1}{n}(\mathbf{1}_n \mathbf{1}_n^\mathsf{T} \otimes \mathbf{I}_d)\mathbf{x}^t\right\|^2,$$
  omitting the factor $\frac{1}{n}$ before $\sum_{i=1}^n \nabla u_i(\bar{\mathbf{x}}^t)$ (whereas the proofs of Theorem 1 and Lemma 9 apply the bound to $\nabla u(\bar{\mathbf{x}}^t) - \bar{\boldsymbol{\nu}}(\mathbf{x}^t) = \frac{1}{n}\sum_{i=1}^n \nabla u_i(\bar{\mathbf{x}}^t) - \frac{1}{n}(\mathbf{1}_n^\mathsf{T} \otimes \mathbf{I}_d)\boldsymbol{\nu}(\mathbf{x}^t)$). At any consensus point $\mathbf{x}^t = \mathbf{1}_n \otimes \bar{\mathbf{x}}^t$ with $n \ge 2$ and $\nabla u(\bar{\mathbf{x}}^t) \ne \mathbf{0}$, the printed right-hand side vanishes while the printed left-hand side equals $(n - 1)^2 \|\nabla u(\bar{\mathbf{x}}^t)\|^2 > 0$.
- **Formalization**: `basic_decentralized_result_2` (`Papers/arxiv_2405_07100/Contraction.lean`) proves `‖globalSmoothGrad gradU (networkAvg x) - networkAvg (stackedGrad gradU x)‖ ^ 2 ≤ L ^ 2 / n * ‖x - consensusLift (networkAvg x)‖ ^ 2`, where `globalSmoothGrad gradU (networkAvg x)` is $\frac{1}{n}\sum_{i=1}^n \nabla u_i(\bar{\mathbf{x}})$.
- **Counterexample in Lean**: `Papers.arxiv_2405_07100.erratum_lemma1_7b_counterexample` (`Papers/arxiv_2405_07100/ErrataCounterexamples.lean`) exhibits a $2$-node network with $1$-smooth local objectives $u_i(z) = z_0 + \frac{1}{2}\|z\|^2$ (`TauCeti.HasLipschitzGrad 1`) evaluated at the consensus vector $x = 0$, where $\frac{L^2}{2}\|x - (\frac{1}{2}\mathbf{1}_2 \mathbf{1}_2^\mathsf{T} \otimes \mathbf{I}_1)x\|^2 = 0 < 1 = \bigl\|\sum_{i=1}^2 \nabla u_i(\bar{x}) - \bar{\boldsymbol{\nu}}(x)\bigr\|^2$.

---

### 5. Initial Batch-Size Scaling $1/b_0^2$ vs. $1/b_0$ in the Initial Tracking Error Bound

- **Source location (`arXiv:2405.07100v2`)**: Proof of Lemma 10, equation (19), propagating into Lemma 10, Theorem 1 (20), and the proof of Corollary 1.
- **Note**: In equation (19), step (i) pulls out $2/b_0^2$ in front of $\sum_{i=1}^n \sum_{r=1}^{b_0} \mathbb{E}\|\nabla f_i(\mathbf{x}_i^1, \xi_i^{1,r}) - \nabla u_i(\mathbf{x}_i^1)\|^2$, and step (ii) replaces $\sum_{r=1}^{b_0} \sigma_i^2$ by $\sigma_i^2$ rather than $b_0 \sigma_i^2$, yielding $\frac{2\bar{\sigma}^2}{b_0^2}$ instead of $\frac{2\bar{\sigma}^2}{b_0}$. (In the proof of Corollary 1, replacing $T^{5/3}$ by $T^{4/3}$ keeps the term strictly lower-order than $T^{2/3}$, so the $\mathcal{O}(\epsilon^{-3/2})$ oracle complexity is unchanged.)
- **Formalization**: `epsilonSeq_init_le` (`Papers/arxiv_2405_07100/Tracking.lean`), `avgIterateProgress_le` (`Papers/arxiv_2405_07100/Descent.lean`), and `meanSquaredStationaryGap_le` (`Papers/arxiv_2405_07100/Convergence.lean`) establish the $1/b_0$ variance scaling $\varepsilon^1 \le \frac{2\bar{\sigma}^2}{b_0} + 2 \sum_{i=1}^n \|\nabla u_i(\bar{\mathbf{x}}^1)\|^2$.
- **Counterexample in Lean**: `Papers.arxiv_2405_07100.erratum_epsilonInit_batch_counterexample` (`Papers/arxiv_2405_07100/ErrataCounterexamples.lean`) constructs a $3$-node complete network with $b_0 = 4$ independent Rademacher gradient samples (`TauCeti.Probability.rademacherMeasure`) of unit variance ($\bar{\sigma}^2 = 3$) and zero expected gradients ($u_i \equiv 0$) satisfying all standing assumptions, for which $\frac{2\bar{\sigma}^2}{b_0^2} + 2\|\nabla u(\mathbf{x}^1)\|^2 = \frac{3}{8} < \frac{1}{2} \le \varepsilon^1$.

---

### 6. Stacked Local Gradient Norm $\sum_{i=1}^n \|\nabla u_i(\bar{\mathbf{x}}^1)\|^2$ vs. Global Gradient Norm $\|\nabla u(\bar{\mathbf{x}}^1)\|^2$

- **Source location (`arXiv:2405.07100v2`)**: Proof of Lemma 10, equation (19), Lemma 10, Theorem 1 (20), and the proof of Corollary 1.
- **Note**: In the derivation of (19), the stacked local gradient vector $\nabla u(\mathbf{x}^1) = [\nabla u_1(\mathbf{x}_1^1)^\mathsf{T}, \dots, \nabla u_n(\mathbf{x}_n^1)^\mathsf{T}]^\mathsf{T} \in \mathbb{R}^{nd}$ has squared norm $\sum_{i=1}^n \|\nabla u_i(\bar{\mathbf{x}}^1)\|^2$, whereas the final line of (19), Lemma 10, and Theorem 1 (20) (printed as $\|\nabla u(\mathbf{x}_1^1)\|^2$) transcribe this term as the squared norm of the averaged global gradient $\|\nabla u(\bar{\mathbf{x}}^1)\|^2 = \bigl\|\frac{1}{n}\sum_{i=1}^n \nabla u_i(\bar{\mathbf{x}}^1)\bigr\|^2$. Because $\varepsilon^1 = \mathbb{E}\|\mathbf{y}^1 - (\mathbf{1}_n \otimes \mathbf{I}_d)\bar{\mathbf{y}}^1\|^2$ measures initial gradient disagreement across agents, heterogeneous local gradients with zero network mean ($\nabla u(\bar{\mathbf{x}}^1) = 0$) still produce $\varepsilon^1 > 0$.
- **Formalization**: `epsilonSeq_init_le` (`Papers/arxiv_2405_07100/Tracking.lean`), `avgIterateProgress_le` (`Papers/arxiv_2405_07100/Descent.lean`), and `meanSquaredStationaryGap_le` (`Papers/arxiv_2405_07100/Convergence.lean`) retain the stacked sum $\sum_{i=1}^n \|\nabla u_i(\bar{\mathbf{x}}^1)\|^2$.
- **Counterexample in Lean**: `Papers.arxiv_2405_07100.erratum_epsilonInit_gradU_counterexample` (`Papers/arxiv_2405_07100/ErrataCounterexamples.lean`) constructs a deterministic $2$-node complete network ($\sigma_i = 0$, $b_0 = 1$) with opposite linear local costs $u_0(x) = x_0$ and $u_1(x) = -x_0$ satisfying all standing assumptions: $\nabla u(\bar{\mathbf{x}}^1) = 0$, so $\frac{2\bar{\sigma}^2}{b_0^2} + 2\|\nabla u(\mathbf{x}^1)\|^2 = 0 < 2 = \varepsilon^1$.

---

### 7. Surrogate Strong-Convexity Threshold Scaling $1/n$ vs. $1/\sqrt{n}$ in Lemma 10 and Theorem 1

- **Source location (`arXiv:2405.07100v2`)**: Lemma 10 (and its proof) and Theorem 1.
- **Note**: Lemma 10 and Theorem 1 assume
  $$\mu \ge \frac{6\sqrt{3}\, L}{n}\left(1 + \frac{8\lambda_{\mathbf{W}}^2}{1 - \lambda_{\mathbf{W}}^2}\right)$$
  with $\beta = \alpha^2$ and $\gamma_1 = 1/\mu$. Substituting $\beta = \alpha^2$ and $\gamma_1 = 1/\mu$ into the constant $C_\mu$ in the proof of Lemma 10 yields the $\alpha$-independent negative contribution $-\frac{9 L^2 \alpha^2 \gamma_1}{n \beta} - \frac{6 \alpha^2 \lambda_{\mathbf{W}}^2 \gamma_1 L^2}{(1 - \lambda_{\mathbf{W}}^2)^2} \cdot \frac{12}{\beta n} = -\frac{9 L^2}{n \mu}\Bigl(1 + \frac{8\lambda_{\mathbf{W}}^2}{(1 - \lambda_{\mathbf{W}}^2)^2}\Bigr)$ against $+\mu - \frac{1}{2\gamma_1} = +\frac{\mu}{2}$. Bounding this $\alpha$-independent contribution by $\frac{\mu}{12}$ (so that $C_\mu \ge \mu/4$ together with the stepsize bounds) requires $\frac{108 L^2}{n}\bigl(1 + \frac{8\rho_{\mathbf{W}}^2}{(1 - \rho_{\mathbf{W}}^2)^2}\bigr) \le \mu^2$, i.e., $\mu \gtrsim L / \sqrt{n}$ rather than $L / n$.
- **Formalization**: `avgIterateProgress_le` (`Papers/arxiv_2405_07100/Descent.lean`), `meanSquaredStationaryGap_le`, and `dmssca_sfo_complexity` (`Papers/arxiv_2405_07100/Convergence.lean`) use the quadratic curvature condition
  $$\frac{108 L^2}{n}\left(1 + \frac{8 \rho_{\mathbf{W}}^2}{(1 - \rho_{\mathbf{W}}^2)^2}\right) \le \mu^2,$$
  along with the linear sufficient condition `(6 * Real.sqrt 3 * L / Real.sqrt n) * (1 + 8 * r / (1 - r)) ≤ μ` proved in `mu_sq_thresh_of_linear_bound` (`Papers/arxiv_2405_07100/Descent.lean`), scaling as $1/\sqrt{n}$.
- **Counterexample in Lean**: `Papers.arxiv_2405_07100.erratum_lemma10_mu_threshold_counterexample` (`Papers/arxiv_2405_07100/ErrataCounterexamples.lean`) constructs a $12$-node complete network with $W_{ii} = 37/400$, $W_{ij} = 33/400$ ($\rho_{\mathbf{W}} = \lambda_{\mathbf{W}} = 1/100$), deterministic opposite linear costs on nodes $0$ and $1$ and zero on nodes $2, \dots, 11$ ($L = 1$, $\sigma_i = 0$), proximal-linear surrogate with $\mu = 1$, and $\alpha = 1/114$, $\beta = \alpha^2$. Every hypothesis of the printed Lemma 10 is satisfied (since $\frac{6\sqrt{3}}{12}\bigl(1 + \frac{8/10000}{1 - 1/10000}\bigr) < 1 = \mu$), yet the printed right-hand side of Lemma 10 equals $0$ ($U \equiv 0$, $U^\star = 0$, $\nabla u(\mathbf{x}^1) = 0$, $\bar{\sigma}^2 = 0$) while the true average progress satisfies $\Delta^2 \ge 1 > 0$. Note that this linear instance refutes the printed Lemma 10 under its $1/n$ threshold while its strict inequality gap on that instance relies jointly on Note 6 ($\|\nabla u(\mathbf{x}^1)\|^2 = 0$).

---

### 8. Surrogate Gradient Smoothness Constant $\hat{L}$ in Theorem 1

- **Source location (`arXiv:2405.07100v2`)**: Theorem 1, equation (20), and step (i) of its proof.
- **Note**: In step (i) of the proof of Theorem 1, the bound $\mathbb{E}\|\nabla \hat{f}_i(\mathbf{x}_i^t, \mathbf{x}_i^t, \xi_i^t) - \nabla \hat{f}_i(\hat{\mathbf{x}}_i^t, \mathbf{x}_i^t, \xi_i^t)\|^2 \le L^2 \mathbb{E}\|\hat{\mathbf{x}}_i^t - \mathbf{x}_i^t\|^2$ is justified by citing Assumption A4 (mean-squared $L$-smoothness of $f_i$). However, Assumptions A5–A6 (tangent matching and $\mu$-strong convexity) require any smooth surrogate $\hat{f}_i(\cdot, \mathbf{x}_i^t, \xi_i^t)$ to have gradient Lipschitz constant $\hat{L} \ge \mu$. In particular, for the proximal-linear surrogate $\hat{f}_i(\mathbf{x}_i, \mathbf{x}_i^t, \xi_i^t) = f_i(\mathbf{x}_i^t, \xi_i^t) + \langle \nabla f_i(\mathbf{x}_i^t, \xi_i^t), \mathbf{x}_i - \mathbf{x}_i^t \rangle + \frac{\mu}{2}\|\mathbf{x}_i - \mathbf{x}_i^t\|^2$ (Section II-B), $\nabla \hat{f}_i(\mathbf{x}_i, \mathbf{x}_i^t, \xi_i^t) - \nabla \hat{f}_i(\hat{\mathbf{x}}_i^t, \mathbf{x}_i^t, \xi_i^t) = \mu(\mathbf{x}_i - \hat{\mathbf{x}}_i^t)$ has Lipschitz constant $\hat{L} = \mu$, which can be arbitrarily larger than $L$.
- **Formalization**: `IsSmoothSurrogate LHat gradFHat` (`Papers/arxiv_2405_07100/Defs.lean`, proved with $\hat{L} = \mu$ for `proxLinearSurrogate` in `isSmoothSurrogate_proxLinearSurrogate`) makes the surrogate gradient smoothness constant $\hat{L}$ explicit in `theorem1Constant` and `meanSquaredStationaryGap_le` (`Papers/arxiv_2405_07100/Convergence.lean`), recovering the printed $8L^2$ coefficient when $\hat{L} = L$ (`theorem1Constant_eq_paper`).
- **Counterexample in Lean**: `Papers.arxiv_2405_07100.erratum_theorem1_LHat_counterexample` (`Papers/arxiv_2405_07100/ErrataCounterexamples.lean`) constructs a deterministic $2$-node complete network with $W_{ii} = 3/4$, $W_{ij} = 1/4$ ($\rho_{\mathbf{W}} = \lambda_{\mathbf{W}} = 1/2$), smooth quadratic cost $f_i(x, \xi) = \frac{L}{2}\|x\|^2$ with $L = 10^{-4}$, nonsmooth regularizer $h(x) = \|x\|$, constraint $g(x) = -1$, initialization $x^1 = e_0$, proximal-linear surrogate with $\mu = \hat{L} = 10$, and $\alpha = 1/200$, $\beta = \alpha^2$: all standing assumptions and stepsize/curvature hypotheses of Theorem 1 hold, yet the printed bound (using $L^2 = 10^{-8}$ in place of $\hat{L}^2 = 100$) is strictly less than $1/2 \le \mathrm{meanSquaredStationaryGap}$ at $T = 2$.

---

### 9. Persistent $\mathcal{O}(\alpha^4)$ and $\mathcal{O}(\alpha^6)$ Variance Terms in the Steady-State Remark

- **Source location (`arXiv:2405.07100v2`)**: Remark following Theorem 1, referencing equation (20).
- **Note**: The remark states that as $T \to \infty$ the mean-squared stationary gap upper bound in (20) reaches the steady-state error $\frac{24 \alpha^2 \bar{\sigma}^2}{n^2} P$ (with an unbound iterate index $t$ inside $\limsup_{T \to \infty}$). In equation (20), the final two variance terms
  $$\frac{72 \alpha^4 \lambda_{\mathbf{W}}^2 \bar{\sigma}^2}{n (1 - \lambda_{\mathbf{W}}^2)} P + \frac{192 \alpha^6 \lambda_{\mathbf{W}}^2 \bar{\sigma}^2}{n (1 - \lambda_{\mathbf{W}}^2)^2} P$$
  have no $1/T$ factor and therefore remain strictly positive as $T \to \infty$ whenever $\rho_{\mathbf{W}} > 0$, $\alpha > 0$, and $\bar{\sigma}^2 > 0$.
- **Formalization**: `steadyStateGapError`, `meanSquaredStationaryGap_transient_steadyState`, and `limsup_meanSquaredStationaryGap_le` (`Papers/arxiv_2405_07100/Convergence.lean`) include all three $T$-independent variance terms $\bigl(\frac{24 \alpha^2 \bar{\sigma}^2}{n^2} + \frac{72 \alpha^4 \rho_{\mathbf{W}}^2 \bar{\sigma}^2}{n(1 - \rho_{\mathbf{W}}^2)} + \frac{192 \alpha^6 \rho_{\mathbf{W}}^2 \bar{\sigma}^2}{n(1 - \rho_{\mathbf{W}}^2)^2}\bigr) P$.
- **Counterexamples in Lean**: `Papers.arxiv_2405_07100.theorem1_rhs_tendsto_steady_state` and `Papers.arxiv_2405_07100.erratum_steady_state_rhs_strictly_larger` (`Papers/arxiv_2405_07100/ErrataCounterexamples.lean`) prove the exact $T \to \infty$ limit of Theorem 1's right-hand side and show that it strictly exceeds $\frac{24 \alpha^2 \bar{\sigma}^2}{n^2} P$ whenever $0 < \rho_{\mathbf{W}} < 1$, $\alpha > 0$, $\bar{\sigma}^2 > 0$, and $P > 0$.

## Source & Attribution

- **Title**: *Analysis of Decentralized Stochastic Successive Convex Approximation for composite non-convex problems*
- **Author(s)**: Basil M. Idrees, Shivangi Dubey Sharma, Ketan Rajawat
- **Copyright**: Copyright © 2024 Basil M. Idrees, Shivangi Dubey Sharma, Ketan Rajawat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07100 (`arXiv:2405.07100v2`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All declarations reside in `namespace Papers.arxiv_2405_07100` and are verified solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved conjecture hypotheses.

- **Sections II–III (Problem Formulation, Algorithm 1, Standing Assumptions, Lemmas 1–10, Theorem 1, Remarks, and Corollary 1)**: Formalized on `EuclideanSpace ℝ (Fin d)`, `PiLp 2`, `SimpleGraph (Fin n)`, `doublyStochastic ℝ (Fin n)`, `Matrix.completeConsensus`, `Matrix.kronIdMap` / `Matrix.kronIdCLM`, `TauCeti.HasLipschitzGrad`, `StrongConvexOn`, `TauCeti.erealCompositeObj`, `VariationalAnalysis.charIndicator`, `TauCeti.subdifferential`, and `ProbabilityTheory.iIndepFun` / conditional expectation. Where `arXiv:2405.07100v2` contains mathematical statement discrepancies (closed vs. open sublevel set $\{g \le 0\}$ vs. $\{g < 0\}$, squared mean-squared smoothness vs. the unsquared equality in Assumption A4, spectral norm $\rho_{\mathbf{W}}$ vs. algebraic largest eigenvalue $\lambda_{\mathbf{W}}$, missing $1/n$ factor on $\sum_i \nabla u_i(\bar{\mathbf{x}}^t)$ in Lemma 1 (14b), initial batch scaling $1/b_0$ vs. $1/b_0^2$, stacked initial gradient sum $\sum_i \|\nabla u_i(\bar{\mathbf{x}}^1)\|^2$ vs. $\|\nabla u(\bar{\mathbf{x}}^1)\|^2$, curvature scaling $1/\sqrt{n}$ vs. $1/n$, surrogate gradient smoothness constant $\hat{L}$, and persistent $\mathcal{O}(\alpha^4, \alpha^6)$ steady-state variance terms), the sharp amended statements are proved alongside counterexamples on genuine problem instances in `Papers/arxiv_2405_07100/ErrataCounterexamples.lean` and documented in `## Formalization Notes`.
- **Section IV (Synthetic Three-Node Non-Convex Example)**: The piecewise-polynomial local stochastic costs, Gaussian $\mathcal{N}(0, 1)$ unbiasedness and unit variance, global $C^{1,1}$ smoothness, boundedness below, coercivity, non-convexity, compact box constraint $|x| \le 2.25$, and exact consensus contraction factors ($1/2 < 2/3$) of the complete and path-tree three-node communication networks are formalized in `Papers/arxiv_2405_07100/SyntheticExample.lean`. Empirical numerical simulation plots (Figures 1–4) are outside formal theorem scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2405_07100.lean` | Top-level umbrella re-exporting all modules for `arXiv:2405.07100v2`. |
| `Papers/arxiv_2405_07100/Network.lean` | Euclidean node/network spaces, consensus projections, composite objective $(\mathcal{P})$ / $(\mathcal{P}_c)$ (Assumption A1), regularized indicator subdifferentials, and network assumption A7 with proof of $\rho_{\mathbf{W}} < 1$. |
| `Papers/arxiv_2405_07100/StochasticOracle.lean` | Sample process, history filtration $\mathcal{H}_k$, stochastic oracle assumptions A2–A4, conditional expectation decoupling, and second-moment bounds. |
| `Papers/arxiv_2405_07100/Defs.lean` | Surrogate assumptions A5–A6, prox-linear surrogate, subproblem existence/uniqueness/measurability, D-MSSCA recursion (Algorithm 1), optimality subgradients, error sequences, stationary gap (6), uniform output, and Lemma 5. |
| `Papers/arxiv_2405_07100/NonVacuity.lean` | Intended-domain 3-node path network joint satisfiability witness for A1–A7 and surrogate regularity. |
| `Papers/arxiv_2405_07100/Contraction.lean` | Lemma 1, Lemma 2, Lemma 3, and Lemma 6. |
| `Papers/arxiv_2405_07100/Tracking.lean` | Lemma 4, Lemma 7, initial gradient-tracking bound (19), and Lemma 8. |
| `Papers/arxiv_2405_07100/Descent.lean` | Trajectory objective integrability, Lemma 9 (global descent inequality), Lemma 10 (average iterate progress bound), and consensus error remark. |
| `Papers/arxiv_2405_07100/Convergence.lean` | Theorem 1 (mean-squared stationary gap and uniform output bounds), steady-state decomposition and `limsup` bound, Corollary 1 ($\mathcal{O}(T^{-2/3})$ rate and $\mathcal{O}(\epsilon^{-3/2})$ per-node SFO complexity), and main-theorem non-vacuity witness. |
| `Papers/arxiv_2405_07100/SyntheticExample.lean` | Section IV synthetic three-node non-convex stochastic problem, Gaussian moments, and complete vs. tree network spectral contraction. |
| `Papers/arxiv_2405_07100/ErrataCounterexamples.lean` | Counterexamples on genuine problem instances satisfying all standing assumptions for each item in `## Formalization Notes`. |
