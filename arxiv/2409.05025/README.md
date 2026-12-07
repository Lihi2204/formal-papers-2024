# Cooperative Learning-Based Framework for VNF Caching and Placement Optimization over Low Earth Orbit Satellite Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`v4.36.0`) of the discrete-time mathematical models, Markov Decision Process (MDP) dynamic programming optimality theory, cooperative Multi-Agent Q-Learning (MAQL) mechanism, Bayesian Optimization (BO) Gaussian Process caching framework, worked examples, and analytical numerical-setup results from `arXiv:2409.05025v1` (`arXiv.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical and indexing discrepancies identified in the compiled LaTeX source `arXiv.tex` (`arXiv:2409.05025v1`) of Khai Doan, Marios Avgeris, Aris Leivadeas, Ioannis Lambadaris, and Wonjae Shin, *Cooperative Learning-Based Framework for VNF Caching and Placement Optimization over Low Earth Orbit Satellite Networks*. For each item, we cite the exact compiled-source location in `arXiv:2409.05025v1`, explain why the literal formula does not hold under the paper's standing model assumptions, point to a compiling Lean counterexample, and record the repaired formalization.

---

### 1. Storage Constraint Range in Eq. (9) and Execution/Forwarding Slot Mutual Exclusion

- **Source location (`arXiv:2409.05025v1`)**: Section III-A (`arXiv.tex` line 283), Section III-C (`arXiv.tex` line 298), Section IV-A (`arXiv.tex` line 414), Eq. (9) (`arXiv.tex` line 510), and accompanying prose on line 514.
- **Note**: Eq. (9) states
  $$g^h_f \le z_{\phi_k, k}, \quad k \notin \left[m_f, m_f + d^h_{f,\phi_k} - 1\right], \quad f = 1, \ldots, l_h,$$
  even with the prose caveat on line 514 exempting $k \in [1, \max(1, m_1 - 1)]$. First, for $f = 1$ when $m_1 = 1$, $[1, \max(1, m_1 - 1)] = \{1\}$ exempts only slot $1$, so at any slot $k > m_1 + d^h_{1,\phi_{m_1}} - 1$ after VNF $1$'s output has already been handed off to VNF $2$ (for example, in Example 1 where $\boldsymbol{\phi} = \{1, 1, 2, 2\}$ and $\mathbf{m} = \{1, 3\}$, at $f = 1$ and $k = 3 \notin \{1\}$ while VNF $2$ executes on Satellite $2$), Eq. (9) still requires $g^1_1 \le z_{\phi_3, 3}$ even though VNF $1$'s output is no longer stored once VNF $2$ begins execution at slot $m_2 = 3$. Second, as stated in Section III-C (line 298), when consecutive VNFs execute back-to-back on the same satellite without intermediate buffering, intermediate output storage is not consumed; Eq. (9) still requires $g^h_1 \le z_{\phi_2, 2}$ at slot $k = 2 \notin \{1\}$ during the execution window of $F^h_2$ on the same satellite, ruling out zero-storage self-chaining. Conversely, whenever consecutive VNFs execute on *different* satellites, Section III-A (line 283), Section III-C (line 298), and Section IV-A (line 414) require one handling action per slot and intermediate storage before cross-satellite forwarding, so execution slots cannot simultaneously forward output to a different satellite.
- **Lean counterexample**:
  - `LiteralConstraint9` (`Papers/arxiv_2409_05025/PlacementModel.lean`) formalizes the literal Eq. (9) range including the line-514 pre-execution exemption $k \notin [1, \max(1, m_1 - 1)]$.
  - `exists_feasible_not_literalConstraint9` (`Papers/arxiv_2409_05025/DynamicProgramming.lean`) constructs a genuine 2-satellite LSN (`ex1LSNSpec`) with $z_{\phi_3, 3} = 0 < g^1_1 = 1$ at slot $k = 3 \notin \{1\}$ where `ex1Placement` is feasible (`PlacementFeasible`) yet violates `LiteralConstraint9`.
  - `zeroStorage_selfChain_feasible` (`Papers/arxiv_2409_05025/DynamicProgramming.lean`) proves that a 2-VNF SFC executed back-to-back on a satellite with zero storage capacity ($Z_0 = 0$) is feasible under the repaired storage interval while failing `LiteralConstraint9` at slot $k = 2 \notin \{1\}$.
- **Formalization**: `PlacementFeasibleAt` and `PlacementFeasible` (`Papers/arxiv_2409_05025/PlacementModel.lean`) enforce storage availability $g^h_f \le z_{\phi_k, k}$ on the output-holding window $[m_f + d^h_{f, \phi_{m_f}}, \mathrm{nextReleaseSlot})$, where $\mathrm{nextReleaseSlot}$ is $m_{f+1}$ for $f < l_h$ and $|\boldsymbol{\phi}| + 1$ for $f = l_h$, together with execution/forwarding slot mutual exclusion ($\phi_k = \phi_{k+1}$ for every execution slot $k \in [m_f, m_f + d^h_{f,\phi_{m_f}} - 1]$ with $k < |\boldsymbol{\phi}|$). This preserves back-to-back same-satellite chaining while guaranteeing that every cross-satellite handoff takes at least one dedicated post-execution storage/forwarding slot (`outputStorageStart_lt_nextReleaseSlot_of_ne`, `not_placementFeasible_crossSat_of_storCap_lt`, `ex1_simultaneous_exec_fwd_not_feasible`).

---

### 2. State Transition Index Shift in Clauses (i)–(ii) and Example 2 Arithmetic

- **Source location (`arXiv:2409.05025v1`)**: Section IV-A, state-transition clauses (i)–(ii) (`arXiv.tex` lines 440–442) and Example 2 (`arXiv.tex` lines 476–477).
- **Note**:
  1. Clause (i) (line 441) assigns $\tilde{r}_{v, k} = r_{v, k+1} - q^h_f$ and $\tilde{z}_{v, k} = z_{v, k+1}$ at the **unshifted** slot index $k \in [m_f, m_f + d^h_{f,v} - 1]$, whereas clause (ii) (line 442) shifts the target index by $-1$ to $m - 1$ ($\tilde{r}_{v, m-1} = r_{v, m}$, $\tilde{z}_{v, m-1} = z_{v, m} - g^h_f$). On Example 2 ($\boldsymbol{\phi} = \{2, 2, 1, 1\}$, $\mathbf{m} = \{1, 3\}$, $d^1_{f,v} = 1$, $q^1_f = 1$, $R_v = 2$), clause (i) at $f = 1, k = m_1 = 1$ gives $\tilde{r}_{2, 1} = r_{2, 2} - 1 = 1$, while clause (ii) at $m = 2 \notin \mathbf{m}$ gives $\tilde{r}_{2, 1} = r_{2, 2} = 2$; similarly at $(v = 1, k = 3)$, clause (i) ($f = 2, k = m_2 = 3$) gives $\tilde{r}_{1, 3} = 1$, while clause (ii) ($m = 4 \notin \mathbf{m}$) gives $\tilde{r}_{1, 3} = 2$.
  2. Line 476 of Example 2 also contains a typographical arithmetic slip $r_{1,3} - 1 = 2 - 1 = 2$ (where $r_{1,3} = 2$ and $q^1_2 = 1$, so $2 - 1 = 1$).
- **Lean counterexample**:
  - `LiteralTransitionClauseI` and `LiteralTransitionClauseII` (`Papers/arxiv_2409_05025/PlacementModel.lean`) formalize the literal clauses (i) and (ii).
  - `ex2_literalTransition_inconsistent` (`Papers/arxiv_2409_05025/DynamicProgramming.lean`) proves `False` from `LiteralTransitionClauseI` and `LiteralTransitionClauseII` on Example 2 (`ex2LSNSpec`, `ex2InitState`, `ex2Placement`).
  - `ex2_line476_arith_discrepancy` (`Papers/arxiv_2409_05025/DynamicProgramming.lean`) records `(2 : ℕ) - 1 ≠ 2`.
- **Formalization**: `shiftedComp`, `shiftedStor`, `dpNextResources`, and `dpNextState` (`Papers/arxiv_2409_05025/PlacementModel.lean`) shift every lookahead index $k \in \{1, \ldots, K - 1\}$ uniformly from $k + 1$ to $k$ (and reset slot $K$ to $(R_v, Z_v)$), subtracting computational demand during execution intervals and storage demand during output-holding intervals. Exact values on Example 2 are verified in `ex2_shiftedComp_values` and `ex2_shiftedStor_values` (`Papers/arxiv_2409_05025/DynamicProgramming.lean`).

---

### 3. Omitted Next-State Expectation in Eq. (6), Discount Indexing, and $\gamma = 1$ in Eq. (5)

- **Source location (`arXiv:2409.05025v1`)**: Section IV-A, Eq. (5) (`arXiv.tex` lines 496–499) and Eq. (6) (`arXiv.tex` lines 500–502).
- **Note**:
  1. Eq. (6) writes
     $$J(\mathbf{x}) = \min_{\mathbf{p}} \left\{ \mathcal{C}(\mathbf{x}, \mathbf{p}) + \gamma \, \mathcal{P}\{\mathbf{x} \xrightarrow{\mathbf{p}} \tilde{\mathbf{x}}\} J(\tilde{\mathbf{x}}) \right\},$$
     omitting the summation over all possible next states $\tilde{\mathbf{x}}$ (corresponding to the stochastic arrival outcomes in Eq. (4)). Evaluating the right-hand side on a single branch $\tilde{\mathbf{x}}$ strictly underestimates the true expected Bellman continuation value whenever $\gamma > 0$ and multiple next-state branches carry positive probability and positive continuation cost.
  2. Line 498 specifies $\gamma \in [0, 1]$ for the infinite-horizon discounted objective in Eq. (5). At $\gamma = 1$, because every arriving request incurs stage cost at least $1$ (assuming $C_p \ge 1$ and $d^h_{f,v} \ge 1$) and arrives with probability $\mu > 0$, the expected stage cost is bounded below by $\mu > 0$ at every step, so the infinite series in Eq. (5) diverges.
  3. Eq. (5) writes the infinite-horizon sum starting at $t = 1$ ($\sum_{t=1}^\infty \gamma^t \mathbb{E}[\mathcal{C}(\mathbf{x}(t), \mathbf{p}(t))]$), whereas the Bellman equation Eq. (6) includes the un-discounted current stage cost $\mathcal{C}(\mathbf{x}, \mathbf{p})$, corresponding to $t = 0$ indexing $\sum_{t=0}^\infty \gamma^t \mathbb{E}[\mathcal{C}(\mathbf{x}(t), \mathbf{p}(t))]$ (the two conventions differ by an overall factor of $\gamma$, and at $\gamma = 0$ Eq. (5) is identically $0$ whereas Eq. (6) gives $\min_{\mathbf{p}} \mathcal{C}(\mathbf{x}, \mathbf{p})$).
- **Lean counterexample**:
  - `literalSingleBranchBellmanValue` (`Papers/arxiv_2409_05025/DynamicProgramming.lean`) formalizes the single-branch expression in Eq. (6).
  - `literalSingleBranch_lt_bellmanQ_ex1`, `literalSingleBranch_lt_bellmanQ_ex2`, `literalSingleBranch_inf_lt_dpOptimalValue_ex1`, and `literalSingleBranch_inf_lt_dpOptimalValue_ex2` (`Papers/arxiv_2409_05025/DynamicProgramming.lean`) prove that the single-branch expression (and its infimum over actions) is strictly smaller than `dpOptimalQValue` and `dpOptimalValue` on Examples 1 and 2 for every $0 < \gamma < 1$, every state, every action, and every single next state.
  - `not_summable_mdpStrategyValue_ex1_at_one` (`Papers/arxiv_2409_05025/DynamicProgramming.lean`) proves that at $\gamma = 1$ on `ex1LSNSpec`, the infinite-horizon cost series fails to be `Summable` for every Markov strategy and every initial state.
- **Formalization**: `dpBellmanOp`, `dpBellmanQOp`, `dpOptimalValue`, `dpOptimalQValue`, `dpPolicyValue`, and `dpStrategyValue` (`Papers/arxiv_2409_05025/DynamicProgramming.lean`) sum $\mathcal{P}\{\mathbf{x} \xrightarrow{\mathbf{p}} \tilde{\mathbf{x}}\} J(\tilde{\mathbf{x}})$ over all next states $\tilde{\mathbf{x}}$, use the $t = 0$ discounted sum convention matching Eq. (6), and restrict the discount factor to $0 \le \gamma < 1$, yielding Bellman contraction (`contractingWith_dpBellmanOp`), fixed-point uniqueness (`dpBellmanOp_dpOptimalValue`), value-iteration convergence (`tendsto_iterate_dpBellmanOp`), $Q^*$–$V^*$ duality (`dpOptimalValue_eq_inf_dpOptimalQValue`, `dpOptimalQValue_eq_cost_add_mul_sum_dpOptimalValue`), greedy policy optimality (`dpPolicyValue_dpGreedyRule`), and Markov-strategy optimality (`dpOptimalValue_eq_sInf_dpStrategyValue`).

---

### 4. Period Slot Wraparound Formula in Section IV-B

- **Source location (`arXiv:2409.05025v1`)**: Section IV-B-4 (`arXiv.tex` line 594, after Eq. (16)).
- **Note**: Line 594 states $1 \le \zeta \le T$ and defines
  $$\zeta = t \, \mathds{1}\{t < T\} + \mathrm{mod}(t, T) \, \mathds{1}\{t \ge T\}.$$
  Whenever $t \ge T$ is an integer multiple of $T$ (for instance $t = T = 2$ in Example 2), $\mathrm{mod}(t, T) = 0$, giving $\zeta = 0 \notin \{1, \ldots, T\}$.
- **Lean counterexample**:
  - `rawPeriodSlot` (`Papers/arxiv_2409_05025/SystemModel.lean`) formalizes $t\,\mathbf{1}\{t < T\} + (t \bmod T)\,\mathbf{1}\{t \ge T\}$.
  - `rawPeriodSlot_ex2_at_two` (`Papers/arxiv_2409_05025/SystemModel.lean`) proves `rawPeriodSlot (networkPeriod ex2LSNSpec.graph) 2 = 0`.
- **Formalization**: `periodSlot T t = ((t - 1) % T) + 1` (`Papers/arxiv_2409_05025/SystemModel.lean`), proved to satisfy `1 ≤ periodSlot T t ≤ T` for all $t \ge 1$ and $T > 0$ (`one_le_periodSlot`, `periodSlot_le`) and to preserve ISL activity (`islActive_periodSlot`).

---

### 5. MAQL Forwarded Storage Index, Eq. (17) Target $\hat{Q}$, and Algorithm 1 Resource Checks

- **Source location (`arXiv:2409.05025v1`)**: Section IV-B-1 (Eq. (13), `arXiv.tex` line 526), Section IV-B-2 (`(A1)` on `arXiv.tex` line 565), Section IV-B-3 (instant cost on `arXiv.tex` line 576), Section IV-B-4 (Eq. (17) and `arXiv.tex` line 608), and Algorithm 1 (lines 5–9 on `arXiv.tex` lines 622–625).
- **Note**:
  1. **Forwarded output storage index**: A request tuple $\mathbf{y}_i = \{h_i, n_i, f_i, \hat{t}_i\}$ (Eq. (13)) records the *next* VNF $f_i \in \{1, \ldots, l_{h_i} + 1\}$ to be executed. When $f_i = 1$, no VNF has executed yet so no intermediate output exists; when $f_i \ge 2$, the data carried with $\mathbf{y}_i$ is the output of the *previously* executed VNF $f_i - 1$, of size $g^{h_i}_{f_i - 1}$ (consistent with Section III-C line 298 and Section IV-A clause (ii)). However, `(A1)` (line 565) writes $z_u \ge g^{h_i}_{f_i}$ for $f_i \ge 2$, and the instant-cost indicator (line 576) writes $\mathds{1}\{z_u \ge g^{h_i}_{f_i}\} + C_p \mathds{1}\{z_u < g^{h_i}_{f_i}\}$ without an $f_i \ge 2$ guard. At $f_i = l_{h_i} + 1$ (all VNFs executed, line 529), $g^{h_i}_{l_{h_i} + 1}$ is out of bounds; at $f_i = 2$ when $g^{h_i}_1 \ne g^{h_i}_2$, checking $g^{h_i}_2$ instead of $g^{h_i}_1$ misclassifies forwarding feasibility and cost.
  2. **Shared Q-value lookup in Eq. (17)**: Line 600 specifies that when satellite $v$ forwards $\mathbf{y}$ to neighbor $u$, $u$ shares $\min_a Q_u^{(\zeta)}(\mathbf{y}, a)$ if the row is populated in $\mathbb{Q}_u$ and $Q_{\mathrm{init}}$ otherwise. However, line 608 defines $\hat{Q} = \min_{a' \in \mathbb{A}_w(\mathbf{y}')} Q_v^{(\zeta)}(\mathbf{y}', a')$, indexing $v$'s own Q-table $Q_v$ instead of $w$'s Q-table $Q_w$ and omitting the unpopulated fallback $Q_{\mathrm{init}}$.
  3. **Resource checks in Algorithm 1**: Lines 5–9 of Algorithm 1 construct $\mathbb{A}_v(\mathbf{y}_i)$ using only ISL activity and VNF installation, omitting the storage guard $z_u \ge g^{h_i}_{f_i - 1}$ in `(A1)` and the computational resource guard $r_v \ge q^{h_i}_{f_i}$ in `(A2)`.
- **Lean counterexamples**:
  - `storErr_separation_at_two` (`Papers/arxiv_2409_05025/MultiAgentQLearning.lean`) shows on SFC `[0, 1]` with `g = ![3, 1]` and receiver storage $2$ at stage $f_i = 2$ that the true forwarded output demand is $3$ (forwarding infeasible, cost $C_p = 100$) whereas the literal index $g^{h_i}_{f_i}$ gives $1$ (falsely permitted, cost $1$).
  - `storErr_end_out_of_bounds` and `rawForwardStorReq?_eq_none_iff` (`Papers/arxiv_2409_05025/MultiAgentQLearning.lean`) show that at $f_i = l_{h_i} + 1$, literal indexing into `storReq` is out of bounds (`none`), whereas `forwardedStorReq` returns $g^{h_i}_{l_{h_i}}$.
  - `sharedMinQ_ne_literalSelfTableHatQ_populated` and `sharedMinQ_ne_literalSelfTableHatQ_unpopulated` (`Papers/arxiv_2409_05025/MultiAgentQLearning.lean`) separate the repaired neighbor-table lookup `sharedMinQ` from the literal self-table formula `literalSelfTableHatQ` in both populated and unpopulated regimes.
  - `availableActions_subset_algo1AvailableActions` and `storErr_algo1_includes_infeasible_forward` (`Papers/arxiv_2409_05025/MultiAgentQLearning.lean`) show that `algo1AvailableActions` includes storage-infeasible forwarding actions excluded by `availableActions`.
- **Formalization**: `forwardedStorReq`, `SubActionPermitted`, `availableActions`, `instantCost`, `sharedMinQ`, and `maqlUpdatedQVal` (`Papers/arxiv_2409_05025/MultiAgentQLearning.lean`).

---

### 6. Search Space Cardinality in Section VI-B-1

- **Source location (`arXiv:2409.05025v1`)**: Section VI-B-1 (`arXiv.tex` line 1063), referring to the search space $\boldsymbol{\Theta}$ defined in Section V-B-1 (`arXiv.tex` line 689).
- **Note**: Section V-B-1 (line 689) defines $\boldsymbol{\Theta}$ as the family of caching strategies $\boldsymbol{\theta}$ satisfying both Condition (i) ($\exists h \in \mathbb{H},\; \mathbb{S}_h \subseteq \boldsymbol{\theta}$) and Condition (ii) (each satellite caches distinct VNFs). In Section VI-B-1 (line 1063), with $V = 3$ satellites, $|\mathbb{F}_v| = 2$ cache slots per satellite, and $\mathbb{S}_1 \cup \mathbb{S}_2 = \{1, 2, 3\}$ (where Table III gives $\mathbb{S}_1 = \{2, 3\}$ and $\mathbb{S}_2 = \{1, 2, 3\}$), the paper states that choosing among the $\binom{3}{2} = 3$ subsets per satellite yields $|\boldsymbol{\Theta}| = 3^3 = 27$ strategies. While $3^3 = 27$ counts all triples satisfying Condition (ii), the two uniform triples $(\{1, 2\}, \{1, 2\}, \{1, 2\})$ and $(\{1, 3\}, \{1, 3\}, \{1, 3\})$ have network-wide union $\{1, 2\}$ and $\{1, 3\}$, respectively, so neither covers $\mathbb{S}_1 = \{2, 3\}$ nor $\mathbb{S}_2 = \{1, 2, 3\}$. Imposing Condition (i) therefore leaves $27 - 2 = 25$ valid caching strategies.
- **Lean verification & counterexample**:
  - `card_setCachingStrategy_sec6B1` (`Papers/arxiv_2409_05025/NumericalResults.lean`) proves that Condition (ii) alone yields $27$ strategies on `sec6B1Spec`.
  - `card_validSetCachingStrategy_sec6B1` (`Papers/arxiv_2409_05025/NumericalResults.lean`) proves that imposing both Condition (i) and Condition (ii) (`ValidSetCachingStrategy`) yields $25$ strategies.

---

### 7. RBF Kernel, Posterior Equations, and PI Boundary Convention in Section V-B

- **Source location (`arXiv:2409.05025v1`)**: Section V-B-2 (`arXiv.tex` line 691), Eqs. (22)–(23) (`arXiv.tex` lines 704–705), and Section V-B-3 Eq. (24) (`arXiv.tex` line 714).
- **Note**:
  1. **Unspecified discrete-to-Euclidean embedding and positive-exponent unsquared RBF kernel**: Line 691 writes $\|\boldsymbol{\theta} - \boldsymbol{\theta}'\|$ on discrete caching tuples without fixing a Euclidean vector embedding, and writes
     $$\mathcal{K}(\boldsymbol{\theta}, \boldsymbol{\theta}') = \exp\left(\frac{1}{2\beta^2}\|\boldsymbol{\theta} - \boldsymbol{\theta}'\|\right)$$
     with a positive sign in the exponent and an unsquared Euclidean norm. Because $\exp(\|\boldsymbol{\theta}_1 - \boldsymbol{\theta}_2\| / (2\beta^2)) > 1$ whenever $\boldsymbol{\theta}_1 \ne \boldsymbol{\theta}_2$ and $\beta \ne 0$, the $2 \times 2$ Gram matrix on $\{\boldsymbol{\theta}_1, \boldsymbol{\theta}_2\}$ has quadratic form $w^\top K w = 2(1 - \exp(\|\boldsymbol{\theta}_1 - \boldsymbol{\theta}_2\|/(2\beta^2))) < 0$ at $w = (1, -1)$ and fails positive semidefiniteness (so it cannot serve as a Gaussian Process covariance kernel).
  2. **Leading prior-mean term in Eq. (22)**: Eq. (22) writes the leading prior-mean term as $\dot{\mu}(\tilde{\boldsymbol{\Theta}})$ rather than the candidate point's prior mean $\mu_0(\boldsymbol{\theta})$, whereas standard Gaussian Process conditioning uses $\mu_0(\boldsymbol{\theta}) + k(\boldsymbol{\theta})^\top K^{-1}(M_\Pi(\tilde{\boldsymbol{\Theta}}) - \mu_0(\tilde{\boldsymbol{\Theta}}))$.
  3. **Posterior variance sign and arguments in Eq. (23)**: Eq. (23) writes
     $$\mathcal{K}(\tilde{\boldsymbol{\theta}}, \boldsymbol{\theta}) = \mathcal{K}(\tilde{\boldsymbol{\theta}}, \tilde{\boldsymbol{\theta}}) + \mathcal{K}(\tilde{\boldsymbol{\theta}}, \tilde{\boldsymbol{\Theta}})^\top \mathcal{K}(\tilde{\boldsymbol{\Theta}}, \tilde{\boldsymbol{\Theta}})^{-1} \mathcal{K}(\boldsymbol{\theta}, \tilde{\boldsymbol{\Theta}})^\top,$$
     using a $+$ sign instead of the Schur-complement subtraction $-$, evaluating the prior variance at $\tilde{\boldsymbol{\theta}}$ instead of $\boldsymbol{\theta}$, and transposing both cross-covariance vectors. At a training point $\boldsymbol{\theta} = \tilde{\boldsymbol{\theta}}_i$, the quadratic form equals $1$, so the $+$ sign produces posterior variance $1 + 1 = 2$ (strictly exceeding the prior variance $1$), whereas the true GP posterior variance at an observed noiseless training point is $1 - 1 = 0$.
  4. **PI boundary totalization at $\dot{\sigma} = 0$**: Eq. (24) defines $I_{\mathrm{PI}}(\boldsymbol{\theta}) = 1 - \Phi((M_{\max} - \dot{\mu}(\boldsymbol{\theta}))/\dot{\sigma}(\boldsymbol{\theta}))$, which is intended for unevaluated candidate strategies $\boldsymbol{\theta} \notin \tilde{\boldsymbol{\Theta}}$ where $\dot{\sigma}(\boldsymbol{\theta}) > 0$ (`gpPosteriorStd_pos_of_not_mem_range`). Extending `boPI` unconditionally to $\mathbb{R}$ via `ProbabilityTheory.gaussianProbImprovement` inherits Lean/Mathlib's `x / 0 = 0` division totalization, giving `boPI mMax mu 0 = 1 / 2` (`boPI_zero_stdDev`) rather than `0`. All freshness and finite-exhaustion optimality theorems (`not_mem_range_of_isMaxOn_boEI`, `boEI_boTrainSet_eq_univ`, `boEI_boBestValue_eq_global_max`) are proved for `boEI`, which branches explicitly on $0 < \dot{\sigma}$ and vanishes at training points with $y_i \le M_{\max}$.
- **Lean counterexamples**:
  - `literalPosExpKernel` and `not_posSemidef_literalPosExpKernel` (`Papers/arxiv_2409_05025/BayesianCaching.lean`) prove that the positive-exponent kernel fails `Matrix.PosSemidef` for every pair $\boldsymbol{\theta}_1 \ne \boldsymbol{\theta}_2$ and every $\beta \ne 0$.
  - `literalAdditivePosterior` and `literalAdditivePosterior_at_train_eq_two` (`Papers/arxiv_2409_05025/BayesianCaching.lean`) prove that the $+$-sign formula evaluates to $2$ at every training point $\tilde{\boldsymbol{\theta}}_i$, whereas `gpPosteriorVar_at_train_eq_zero` proves the true posterior variance vanishes (`0`).
- **Formalization**: `cacheEmbed` (`Papers/arxiv_2409_05025/BayesianCaching.lean`) supplies an injective one-hot Euclidean embedding on `CachingStrategy`, `cachingRBFKernel` uses the squared-exponential kernel $\exp(-\frac{1}{2\beta^2}\|\boldsymbol{\theta} - \boldsymbol{\theta}'\|_2^2)$ (proved strictly positive definite on pairwise distinct strategies for $\beta \ne 0$ in `posDef_cachingRBFGramMatrix`), `gpPosteriorMean` uses the candidate prior mean $\mu_0(\boldsymbol{\theta})$, and `gpPosteriorVar` / `gpPosteriorCov` (`Papers/arxiv_2409_05025/BayesianCaching.lean`) use the Schur-complement subtraction $1 - k(\boldsymbol{\theta})^\top K^{-1} k(\boldsymbol{\theta})$ (proved to satisfy $0 \le \dot{\sigma}^2(\boldsymbol{\theta}) \le 1$, vanishing on training points, and strictly positive outside the training set in `gpPosteriorVar_nonneg`, `gpPosteriorVar_le_one`, `gpPosteriorVar_at_train_eq_zero`, and `gpPosteriorVar_pos_of_not_mem_range`).

## Source & Attribution

- **Title**: *Cooperative Learning-Based Framework for VNF Caching and Placement Optimization over Low Earth Orbit Satellite Networks*
- **Author(s)**: Khai Doan, Marios Avgeris, Aris Leivadeas, Ioannis Lambadaris, Wonjae Shin
- **Copyright**: Copyright © 2024 Khai Doan, Marios Avgeris, Aris Leivadeas, Ioannis Lambadaris, Wonjae Shin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.05025 (`arXiv:2409.05025v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

- **Axioms**: Every theorem in `Papers.arxiv_2409_05025` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.
- **Formalized Content**:
  - **Section III (System Model)**: Periodic inter-satellite link (ISL) schedules $e_{v,u}(t)$, global connectivity period $T = \mathrm{lcm}_{u,v} T_{u,v}$, $1$-based period slot wraparound $\zeta \in \{1, \ldots, T\}$, service function chains (SFCs), full LEO satellite network (LSN) specifications, stochastic request arrival distributions, and worked Examples 1–2.
  - **Section IV-A (Dynamic Programming Formulation)**: Placement plans $\mathbf{p} = \{\boldsymbol{\phi}, \mathbf{m}\}$ (plus rejection $\mathbf{p} = \emptyset$), bounded lookahead system states over $K = \max_h D_h$ slots, delay/computational/storage/caching/ISL feasibility constraints, shifted resource transitions, finite bounded action spaces, stochastic MDP transition kernel and stage cost, Bellman operator contraction, value-iteration convergence, $Q^*$–$V^*$ duality, greedy stationary policy optimality, Markov-strategy optimality for $0 \le \gamma < 1$, and worked Examples 1–2.
  - **Section IV-B (Cooperative Multi-Agent Q-Learning)**: Agent states and timestamp-ordered request buffers, $V + 2$ satellite sub-actions (`(A1)`–`(A4)`), available action sets, instant and discounted buffer costs, cooperative Q-table sharing and convex-combination Q-updates, `argmin` action selection, and worked Example 3.
  - **Section V (Bayesian Optimization for VNF Caching)**: Ordered-slot caching strategies $\boldsymbol{\theta}$, empirical request serving rate $M_{\Pi}(\boldsymbol{\theta})$, non-serviceability theorem under optimal DP placement when no SFC's VNF set is covered by $\boldsymbol{\theta}$, set-caching search space $\boldsymbol{\Theta}$ under Conditions (i)–(ii) and exact product-of-binomials cardinality, injective Euclidean strategy embedding, squared-exponential RBF Gram matrix positive definiteness and invertibility, Gaussian Process posterior mean and Schur-complement variance/covariance, PI/EI/UCB/LCB acquisition calculus, and Algorithm 2 BO outer-loop monotonicity and finite search-space optimality.
  - **Section VI (Numerical Setup Combinatorics & Distributions)**: Exact 3-satellite search-space counts in Section VI-B-1 (Table III: $27$ Condition-(ii) triples vs $25$ Condition-(i)+(ii) valid strategies), Algorithm 3 random SFC sample-space bijection and cardinality $\sum_{\nu=1}^{10} \nu!\binom{10}{\nu} = 9864100$, and Zipf VNF popularity distribution $\mathcal{D}_F$ anti-monotonicity for $\chi > 0$ and top-1 popularity concentration growth from $\chi = 1.5$ to $\chi = 4$.
- **Empirical Simulation Plots (Section VI)**: Continuous-time satellite orbital mechanics, packet-level discrete-event network simulation traces, and empirical RL/BO training convergence curves across random seeds in Section VI represent empirical discrete-event experiments outside the mathematical theorems and definitions of the paper.

## Module Overview

Package namespace: `Papers.arxiv_2409_05025` (modules under [`Papers/arxiv_2409_05025/`](Papers/arxiv_2409_05025/)).

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section III (Communication, SFCs, Arrivals, Examples 1–2) | [`SystemModel.lean`](Papers/arxiv_2409_05025/SystemModel.lean) | `PeriodicLink`, `periodicWindowLink`, `LSNLinkGraph`, `networkPeriod`, `periodSlot`, `ServiceChain`, `LSNSpec`, `IsArrivalDist`, `ex1LSNSpec`, `ex2LSNSpec` |
| Section IV-A Part 1 (Placements, States, Constraints, Transitions) | [`PlacementModel.lean`](Papers/arxiv_2409_05025/PlacementModel.lean) | `ActivePlacement`, `PlacementPlan`, `DPState`, `PlacementFeasibleAt`, `PlacementFeasible`, `shiftedComp`, `shiftedStor`, `BoundedActivePlacement`, `dpNextResources`, `dpNextState` |
| Section IV-A Part 2 (MDP Bellman Equations, Optimality, Examples 1–2) | [`DynamicProgramming.lean`](Papers/arxiv_2409_05025/DynamicProgramming.lean) | `dpArrivalProb`, `dpTransProb`, `dpStageCost`, `dpBellmanOp`, `dpOptimalValue`, `dpBellmanQOp`, `dpOptimalQValue`, `dpGreedyRule`, `dpPolicyValue_dpGreedyRule`, `dpOptimalValue_eq_sInf_dpStrategyValue`, `ex1Placement_feasible`, `ex2Placement_feasible` |
| Section IV-B (Cooperative MAQL, Algorithm 1, Example 3) | [`MultiAgentQLearning.lean`](Papers/arxiv_2409_05025/MultiAgentQLearning.lean) | `MAQLRequest`, `AgentState`, `IsTimestampOrdered`, `SatSubAction`, `SubActionPermitted`, `availableActions`, `instantCost`, `agentTotalCost`, `QTableSpec`, `sharedMinQ`, `maqlQUpdate`, `maqlUpdatedQVal`, `maqlBestAction`, `ex3LSNSpec` |
| Section V (VNF Caching, GP Surrogate, Acquisitions, Algorithm 2) | [`BayesianCaching.lean`](Papers/arxiv_2409_05025/BayesianCaching.lean) | `CachingStrategy`, `empiricalServingRate`, `dpGreedyRule_eq_none_of_no_chain_covered`, `SetCachingStrategy`, `ValidSetCachingStrategy`, `card_setCachingStrategy`, `cacheEmbed`, `cachingRBFKernel`, `posDef_cachingRBFGramMatrix`, `gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorCov`, `boPI`, `boEI`, `boUCB`, `boLCB`, `boTrainSet`, `boBestValue`, `boBestValue_eq_global_max`, `boEI_boBestValue_eq_global_max` |
| Section VI (Search-Space Counts, Algorithm 3, Zipf Popularity) | [`NumericalResults.lean`](Papers/arxiv_2409_05025/NumericalResults.lean) | `sec6B1Spec`, `card_setCachingStrategy_sec6B1`, `card_validSetCachingStrategy_sec6B1`, `OrderedVnfSequence`, `orderedVnfSequenceEquiv`, `card_orderedVnfSequence`, `card_orderedVnfSequence_ten`, `zipfVnfProb`, `isProbDist_zipfVnfProb`, `zipfVnfProb_strictAnti`, `zipfVnfProb_ten_top_one_half_lt_four` |
