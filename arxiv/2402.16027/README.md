# Enhancing xURLLC with RSMA-Assisted Massive-MIMO Networks: Performance Analysis and Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yuang Chen, Hancheng Lu, Chenwu Zhang, Yansha Deng, and
Arumugam Nallanathan, *Enhancing xURLLC with RSMA-Assisted Massive-MIMO Networks: Performance
Analysis and Optimization* (`arXiv:2402.16027v1`, 2024), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Yuang Chen,
Hancheng Lu, Chenwu Zhang, Yansha Deng, and Arumugam Nallanathan, *Enhancing xURLLC with
RSMA-Assisted Massive-MIMO Networks: Performance Analysis and Optimization* (`arXiv:2402.16027v1`,
compiled source `arXiv_RSMA_mMIMO_xURLLC.tex`). Each entry cites the
exact compiled source location, states the mathematical discrepancy, and references both the
compiling Lean counterexample on canonical carriers and the sharp amended statement proved in
`Papers.arxiv_2402_16027`.

---

### 1. Channel-Estimation Quality Factor Range and Uncorrelated Limit (`Section II-C`, `Eq. (12)`)

- **Compiled source location (`arXiv:2402.16027v1`)**: `Section II-C`, `Eq. (12)` (line 268) and the
  accompanying prose at line 272: *"where $\varpi_u \to 0$ indicates that the CSI can be estimated
  perfectly, while $\varpi_u \to 1$ denotes that the estimated channel is uncorrelated with the
  actual channel."*
- **Note**: Under `Eq. (12)`, the channel-estimation quality factor is defined by
  $$\varpi_u = \frac{\sqrt{N_p \rho_p}\,\kappa_u}{1 + N_p \rho_p \kappa_u}.$$
  As the pilot blocklength $N_p \to +\infty$, $\varpi_u \to 0$, which agrees with the perfect-CSI
  limit used in `Section III-C`. However, in the uncorrelated regime $N_p \to 0^+$ (where pilot
  energy $N_p \rho_p \to 0$ and the MMSE estimate $\widehat{\mathbf{g}}_u$ becomes uncorrelated
  with $\mathbf{g}_u$), $\varpi_u$ also converges to $0$ rather than $1$. Moreover, as a function of
  $N_p \rho_p > 0$, $\varpi_u$ attains its maximum $\sqrt{\kappa_u}/2$ at $N_p \rho_p \kappa_u = 1$,
  so $\varpi_u$ can reach or exceed $1$ whenever $\kappa_u \ge 4$. The $[0, 1]$ interpolation
  between uncorrelated estimation ($0$) and perfect CSI ($1$) instead characterizes the MMSE signal
  weight $\frac{N_p \rho_p \kappa_u}{1 + N_p \rho_p \kappa_u}$ in `Eq. (6)` (equivalently, $1 \to 0$
  characterizes the normalized MSE $\frac{1}{1 + N_p \rho_p \kappa_u}$).
- **Lean counterexamples**:
  - `Papers.arxiv_2402_16027.tendsto_channelEstQuality_nhdsWithin_zero` (`SystemModel.lean`):
    proves $\lim_{N_p \to 0^+} \varpi_u(N_p) = 0$ (not $1$) for every `NetworkParams` and user $u$.
  - `Papers.arxiv_2402_16027.exists_channelEstQuality_eq_one` (`SystemModel.lean`): constructs a
    valid `NetworkParams` witness (`p.IsValid`) with $N_p = 16 > 0$, $\rho_p = 1/64$, and
    $\kappa_0 = 4$ (pilot SNR $N_p \rho_p \kappa_0 = 1/4 > 0$, $\sqrt{N_p \rho_p} = 1/2$) where
    $\varpi_0 = 1$.
- **Amended statements**:
  - `Papers.arxiv_2402_16027.tendsto_channelEstQuality_atTop_zero`: $\lim_{N_p \to +\infty}
    \varpi_u(N_p) = 0$ for every valid network parameter tuple.
  - `Papers.arxiv_2402_16027.channelEstQuality_lt_one`: $\varpi_u < 1$ holds for all $N_p \ge 0$
    whenever $\kappa_u < 4$ (which holds for all physical path losses at distances $d_u > \lambda /
    (8\pi)$).
  - `Papers.arxiv_2402_16027.mmseSignalWeight` and
    `Papers.arxiv_2402_16027.tendsto_mmseSignalWeight_atTop_one`: establishes the $[0, 1]$
    interpolation to $1$ as $N_p \to +\infty$ for the MMSE signal weight of `Eq. (6)`.

---

### 2. Exact Integral vs. Substitution Approximation for $\widetilde{\Pi}_2$ (`Section III-B`, `Lemma 1`, `Eq. (24)` vs. `Eq. (A-5)`)

- **Compiled source location (`arXiv:2402.16027v1`)**: `Section III-B`, `Lemma 1` (`Eq. (24)`,
  lines 426–428) and `Appendix A`, `Eq. (A-5)` (lines 1256–1258).
- **Note**: `Eq. (24)` defines $\widetilde{\Pi}_2 = \mathbb{E}\!\left[\frac{\kappa_u^{3/2}}{1 + N_p \rho_p \kappa_u}\right]$ and writes an exact equality to a closed-form expression involving $\sqrt{X_{\max}^{(1)}}$ and $\log(X_{\max}^{(1)} / X_{\min}^{(1)})$. In `Appendix A` (`Eq. (A-5)`), the derivation substitutes $X_1 = \frac{\kappa_u}{1 + N_p \rho_p \kappa_u}$ (dropping a factor of $\kappa_u^{1/2}$ from the integrand) and integrates $\mathbb{E}[X_1]$ instead of $\mathbb{E}[\kappa_u^{3/2} / (1 + N_p \rho_p \kappa_u)]$. Whenever $0 < \kappa_u < 1$ on the annular cell $(R_{\min}, R_{\max})$, $\kappa_u^{3/2} < \kappa_u$ everywhere, so $\widetilde{\Pi}_2 < \mathbb{E}[X_1]$ strictly.
- **Lean counterexamples**:
  - `Papers.arxiv_2402_16027.piTilde2_lt_piTilde2Approx` (`ChannelExpectations.lean`): proves
    $\widetilde{\Pi}_2(\lambda, \tilde{h}, a, R_{\min}, R_{\max}) < \mathbb{E}[X_1]$ whenever
    $\lambda > 0$, $a > 0$, $0 < R_{\min} < R_{\max}$, and $\kappa(R_{\min}) < 1$.
  - `Papers.arxiv_2402_16027.witness_piTilde2_strictly_lt_approx` (`ChannelExpectations.lean`):
    concrete annular witness with $\lambda = 4\pi$, $\tilde{h} = 0$, $a = 1$, $R_{\min} = 2$,
    $R_{\max} = 3$ proving $\widetilde{\Pi}_2 < \widetilde{\Pi}_2^{\mathrm{approx}}$.
- **Formalized statement**:
  - `Papers.arxiv_2402_16027.piTilde2Approx_eq` (`ChannelExpectations.lean`): proves the exact
    closed-form evaluation for $\mathbb{E}[X_1] = \mathbb{E}[\kappa_u / (1 + N_p \rho_p \kappa_u)]$.

---

### 3. Asymptotic Pilot-SNR Scaling of $\widetilde{\Pi}_4$ and $\widetilde{\Pi}_5$ (`Section III-B`, `Lemma 1`, `Eqs. (26)`–`(27)`)

- **Compiled source location (`arXiv:2402.16027v1`)**: `Section III-B`, `Lemma 1` (`Eq. (26)`
  branch 1 at line 456, and `Eq. (27)` branches 2 and 3 at lines 469–470).
- **Note**:
  1. In `Eq. (26)`, the high-pilot-SNR branch ($N_p \rho_p \kappa_u \gg 1$) states
     $$\widetilde{\Pi}_4 = \mathbb{E}\!\left[\frac{\kappa_u^4}{(1 + N_p \rho_p \kappa_u)^2}\right] \approx \frac{\lambda^6 (R_{\max}^2 + R_{\min}^2)}{(4\pi)^6 (N_p \rho_p)^3 R_{\max}^4 R_{\min}^4},$$
     which scales as $(N_p \rho_p)^{-3}$. However, as $a = N_p \rho_p \to +\infty$, $\frac{\kappa_u^4}{(1 + a \kappa_u)^2} = a^{-2} \kappa_u^2 \left(\frac{a\kappa_u}{1 + a\kappa_u}\right)^2 \to a^{-2} \kappa_u^2$, so the true leading-order asymptotics scale as $(N_p \rho_p)^{-2}$ with coefficient $\mathbb{E}[\kappa_u^2] = \frac{\lambda^4}{(4\pi)^4 R_{\max}^2 R_{\min}^2}$ (at $\tilde{h} = 0$).
  2. In `Eq. (27)`, the low-pilot-SNR ($0 < N_p \rho_p \kappa_u \ll 1$) and moderate-pilot-SNR ($N_p \rho_p \kappa_u \approx 1$) branches duplicate the same $(N_p \rho_p)^{-3}$ expression from `Eq. (26)`, which diverges as $N_p \rho_p \to 0^+$. As $a = N_p \rho_p \to 0^+$, $\widetilde{\Pi}_5 = \mathbb{E}\!\left[\frac{\kappa_u^2}{1 + a \kappa_u}\right]$ converges to the finite limit $\mathbb{E}[\kappa_u^2] = \frac{\lambda^4}{(4\pi)^4 R_{\max}^2 R_{\min}^2}$.
- **Lean counterexamples and amended statements**:
  - `Papers.arxiv_2402_16027.tendsto_sq_mul_piTilde4_atTop` (`ChannelExpectations.lean`): proves
    $\lim_{a \to +\infty} a^2 \widetilde{\Pi}_4(\lambda, 0, a, R_{\min}, R_{\max}) =
    \frac{\lambda^4}{(4\pi)^4 R_{\max}^2 R_{\min}^2} > 0$ for $\lambda > 0$ and $0 < R_{\min} < R_{\max}$,
    refuting $O(a^{-3})$ decay and establishing the exact $a^{-2}$ scaling.
  - `Papers.arxiv_2402_16027.tendsto_piTilde5_nhdsGT_zero` (`ChannelExpectations.lean`): proves
    $\lim_{a \to 0^+} \widetilde{\Pi}_5(\lambda, 0, a, R_{\min}, R_{\max}) =
    \frac{\lambda^4}{(4\pi)^4 R_{\max}^2 R_{\min}^2}$ (finite limit as $a \to 0^+$).
  - `Papers.arxiv_2402_16027.piTilde5_moderate_eq` (`ChannelExpectations.lean`): proves the
    moderate-SNR ($1 + a\kappa_u \mapsto 2$) value $\frac{\lambda^4}{2(4\pi)^4 R_{\max}^2 R_{\min}^2}$.

---

### 4. Fourth-Order Gaussian Cross-Moments and ZF Private-Stream Interference (`Section III-B`, `Theorem 1`, `Eqs. (28a)`–`(28c)`, `(30)`–`(37)`)

- **Compiled source location (`arXiv:2402.16027v1`)**: `Section III-B`, `Theorem 1` (lines 495–507,
  `Eqs. (28a)`–`(28c)` at lines 499–501) and its proof (`Eqs. (30)`–`(37)`, lines 511–595).
- **Statement discrepancies**:
  1. **Cross-user and cross-antenna Gaussian moments (`Eqs. (31)`–`(36)`)**: Under the paper's
     independent zero-mean Gaussian fading and pilot-noise model (`Section II-A–B`, `Eqs. (1)`,
     `(6)`, `(10)`), `Eqs. (31)`–`(34)` assign nonzero expectations to products of independent
     zero-mean random variables (such as $\mathbb{E}[F_k] \neq 0$ and $\mathbb{E}[D_{k,n}] \neq 0$
     in `Eqs. (33b)` and `(34b)`, despite $\mathbb{E}[g_{k,n}^{(j)}] = 0$ and
     $\mathbb{E}[n_p^{(j)}] = 0$), generating cross-user $\xi_k \xi_v$ terms in `Eq. (36)` (also
     printed with inner index $v \neq u$ instead of $v \neq k$ and $\widetilde{\Pi}_2$ in place
     of $\widetilde{\Pi}_1$). Evaluating the exact fourth-order Gaussian moment on
     `ProbabilityTheory.stdRealGaussianPi` via Wick's pairing theorem shows that all cross-user
     ($k \neq u$) and distinct-antenna ($t \neq n$) cross-terms vanish identically, while the
     self-user ($k = u$) fourth-moment term carries the coherent Gaussian factor $N_T(N_T + 1)$
     (`rayleighCommonGain`).
  2. **ZF private-precoder interference (`Eq. (37)`)**: `Eq. (37)` (line 591) writes
     $\sum_{k=1}^U \mathrm{Var}[\sqrt{\rho_{p,k}}\mathbf{g}_u^{(j)}\mathbf{w}_{p,k} s_{p,k}] =
     \kappa_u \Psi \sum_{k=1}^U \rho_{p,k}$, attributing the matched-filter common-precoder channel
     gain $\kappa_u \Psi$ to every zero-forcing private precoder $\mathbf{w}_{p,k}$ (`Eq. (8)`).
     However, `zfPrecoderMatrix` is independent of $\xi$ and $\Psi$ and satisfies
     $\mathbf{Z}^{\mathrm{T}}\mathbf{W}_p = \sqrt{N_T - N_R}\,\mathbf{I}_U$, so under exact CSI
     all inter-user private interference ($k \neq u$) vanishes identically rather than equaling
     $\rho_{p,k} \kappa_u \Psi$.
- **Lean counterexamples**:
  - `Papers.arxiv_2402_16027.exists_rayleighCommonGain_ne_eq32` (`ClosedFormSINR.lean`): for
    $U = 2$, $N_T = 2$, $a = 1$, $\bar{h} = 1$, $\boldsymbol{\kappa} = (1, 1)$, and
    $\boldsymbol{\xi} = (1/2, 1/2)$ ($\sum_{k=0}^1 \xi_k^2 = 1/2 = 1/N_T$), proves
    `rayleighCommonGain` $= 7/8 \neq 5/2$ (`Eq. (32)` / `Eq. (36)` value at $\Pi_1 = \Pi_2 = \Pi_5
    = 1/2$, $\Pi_3 = \Pi_4 = 1/4$).
  - `Papers.arxiv_2402_16027.exists_zfPrecoder_cross_talk_zero_vs_eq37` (`ClosedFormSINR.lean`):
    exhibits a full-column-rank channel matrix $\mathbf{Z} \in \mathbb{C}^{3 \times 2}$ ($N_T = 3,
    N_R = 1, U = 2$) where `zfPrecoderMatrix` gives zero inter-user cross-talk
    $\mathbf{Z}_{\cdot,0}^{\mathrm{T}}\mathbf{w}_{p,1} = 0$, whereas `Eq. (37)` assigns strictly
    positive interference $\rho_{p,1}\kappa_0\Psi > 0$.
- **Amended statements**:
  - `Papers.arxiv_2402_16027.commonPrecoder_rayleigh_secondMoment` and
    `Papers.arxiv_2402_16027.commonPrecoder_rayleigh_signalVar` (`ClosedFormSINR.lean`): prove
    the exact Gaussian common-stream signal variance `commonPower * rayleighCommonGain N_T u a hBar
    kappa xi` directly on `SystemModel.commonPrecoder` and `SystemModel.complexVar`.
  - `Papers.arxiv_2402_16027.zfPrecoder_exact_csi_privateSINR` (`ClosedFormSINR.lean`): proves
    exact inter-user interference cancellation on `SystemModel.zfPrecoderMatrix` and
    `SystemModel.privateSINR`.
  - `Papers.arxiv_2402_16027.theorem1_closedFormSINR_of_effectiveGain` (`ClosedFormSINR.lean`):
    derives `Eqs. (28a)`–`(28c)` directly on `SystemModel.commonSINR`, `SystemModel.privateSINR`,
    and `SystemModel.privateSINRFailedSIC` under the effective-channel-gain model
    $\mathbb{E}[\|\mathbf{g}_u^{(j)}\mathbf{w}_c\|^2] = \kappa_u \Psi$ and
    $\mathbb{E}[\|\mathbf{g}_u^{(j)}\mathbf{w}_{p,k}\|^2] = \kappa_u \Psi$.

---

### 5. Activity of Reliability Constraints at Optimal Solutions (`Section III-C`, `Corollary 1`, `Eqs. (38b)`–`(38c)`)

- **Compiled source location (`arXiv:2402.16027v1`)**: `Section III-C`, `Corollary 1` (line 646)
  and `Appendix C` (line 1406): *"The reliability constraints (38b) and (38c) are active at the
  optimal solutions."* (And line 1406: *"we can conclude that
  $\varepsilon_{c,u}(N_d, \boldsymbol{\rho}, \mathcal{R}_c) = \varepsilon_{\mathrm{th}}$ can be always
  guaranteed at the optimal solutions. Similarly, we can prove that constraint (38c) is active at
  the optimal solutions."*)
- **Note**:
  1. **Common-stream reliability (`Eq. (38b)`)**: Because $\mathcal{R}_c$ is a single common scalar shared across all users $u \in \mathcal{U}$, whenever $U \ge 2$ users have distinct distances $d_{u_0} \neq d_{u_1}$ (hence distinct $\kappa_{u_0} \neq \kappa_{u_1}$ and distinct $\Gamma_{c, u_0} \neq \Gamma_{c, u_1}$ when $\rho_c > 0$), $\varepsilon_{c,u}(N_d, \boldsymbol{\rho}, \mathcal{R}_c) = \varepsilon_{\mathrm{th}}$ cannot hold simultaneously for all $u \in \mathcal{U}$; at most the bottleneck user $\arg\min_{u \in \mathcal{U}} C_{c,u}$ attains equality.
  2. **Boundary activity vs. interior ETR maximum (`Eqs. (38b)`–`(38c)`)**: The effective transmission rate $R(1 - \varepsilon(R))$ is strictly concave on $(0, R^\uparrow)$ (as established in `Lemma 4` and `Lemma 5`), rather than monotone up to the reliability threshold $R^\uparrow = Q^{-1}\text{-level}$. Equality $\varepsilon = \varepsilon_{\mathrm{th}}$ holds at optimality if and only if the marginal ETR $\frac{\partial}{\partial R}[R(1 - \varepsilon(R))]\big|_{R = R^\uparrow} = (1 - \varepsilon_{\mathrm{th}}) - R^\uparrow \beta \phi(Q^{-1}(\varepsilon_{\mathrm{th}})) \ge 0$. When this boundary derivative is negative, an interior rate $R < R^\uparrow$ achieves strictly greater ETR than $R^\uparrow$.
- **Lean counterexamples**:
  - `Papers.arxiv_2402_16027.exists_not_all_commonDEP_eq_epsTh` (`ProblemFormulation.lean`): proves
    that whenever $U \ge 2$ users have distinct distances $d_{u_0} \neq d_{u_1}$ and $\rho_c > 0$,
    it is impossible for $\varepsilon_{c,u} = \varepsilon_{\mathrm{th}}$ to hold for all $u$.
  - `Papers.arxiv_2402_16027.exists_interior_etr_strictly_gt_boundary` (`ProblemFormulation.lean`):
    exhibits $N_d = 100 > 0$, $\Gamma = 15 > 0$, $\varepsilon_{\mathrm{th}} = Q(1) \in (0, 1/2)$, and
    an interior rate $R \in (0, R^\uparrow)$ with $\varepsilon(R) < \varepsilon_{\mathrm{th}}$ and
    $R(1 - \varepsilon(R)) > R^\uparrow(1 - \varepsilon_{\mathrm{th}})$.
- **Amended statements**:
  - `Papers.arxiv_2402_16027.corollary1_common_bottleneck_active` and
    `Papers.arxiv_2402_16027.corollary1_private_reliability_active` (`ProblemFormulation.lean`):
    prove exact bottleneck/boundary activity under the nonnegativity condition on the marginal ETR
    at $R^\uparrow$.

---

### 6. Coordinatewise Monotonicity of $g(N_d, \boldsymbol{\Gamma}, R)$ for Heterogeneous Per-Antenna SINRs (`Section III-D`, `Lemma 3`)

- **Compiled source location (`arXiv:2402.16027v1`)**: `Section III-D`, `Lemma 3` (line 692) and
  `Appendix D` (line 1417): *"The function $g(N_d, \boldsymbol{\Gamma}, R)$ is a monotonically
  increasing concave function with respect to $\boldsymbol{\Gamma}$."*
- **Note**: In `Eqs. (42)`–`(43)` and `Theorem 1`, all $N_R$ receive antennas share an identical scalar SINR $\boldsymbol{\Gamma} = (\gamma, \dots, \gamma)$, in which regime $\gamma \mapsto g(N_d, (\gamma, \dots, \gamma), R)$ is indeed strictly increasing and strictly concave on $(0, \infty)$. For general heterogeneous multi-antenna vectors $\boldsymbol{\Gamma} \in (0, \infty)^{N_R}$ with $N_R \ge 2$, however, increasing one weak-antenna SINR coordinate can increase the channel dispersion $\mathcal{V}(\Gamma^{(j)}) = 1 - (1 + \Gamma^{(j)})^{-2}$ faster than $\log_2(1 + \Gamma^{(j)})$, causing $g(N_d, \boldsymbol{\Gamma}, R)$ to strictly decrease.
- **Lean counterexample**:
  - `Papers.arxiv_2402_16027.lemma3_heterogeneous_not_monotone` (`Subproblems.lean`): proves
    $g(1, (1000, 1/100), 0) < g(1, (1000, 1/1000), 0)$ for $N_R = 2$, $N_d = 1$, $R = 0$.
- **Amended statements**:
  - `Papers.arxiv_2402_16027.lemma3_homogeneous_normalArg_strictMonoOn`,
    `Papers.arxiv_2402_16027.lemma3_homogeneous_normalArg_strictConcaveOn`, and
    `Papers.arxiv_2402_16027.lemma3_homogeneous_hypograph_convex` (`Subproblems.lean`): prove
    strict monotonicity, strict concavity, and hypograph convexity on the homogeneous multi-antenna
    locus $\boldsymbol{\Gamma} = (\gamma, \dots, \gamma)$ used in `Eqs. (42)`–`(43)`.

---

### 7. Joint Non-Concavity of the Bilinear SCA Ratio Surrogate and Per-User Common-Rate Bound (`Section III-D–E`, `Eqs. (45a)`, `(45c)`, `(53)`)

- **Compiled source location (`arXiv:2402.16027v1`)**:
  - `Section III-D`, `Eqs. (45a)` and `(45c)` (lines 752–758): asserts that
    $\mathscr{C}_u \le \frac{2\rho_c}{\mathscr{E}_u^{[t]}} - \frac{\rho_c \mathscr{E}_u}{(\mathscr{E}_u^{[t]})^2}$
    and $\mathscr{D}_u \le \frac{2\rho_{p,u}}{\mathscr{F}_u^{[t]}} - \frac{\rho_{p,u} \mathscr{F}_u}{(\mathscr{F}_u^{[t]})^2}$
    are convex constraints in $\widetilde{\mathcal{P}}4$ (`Eq. (46)`).
  - `Section III-E`, `Eq. (53)` (lines 895–903): defines
    $\mathcal{R}_{c,u}^{\max} = \max\{\mathcal{R}_c - \mathcal{R}_{p,u}^*, 0\}$ and sets
    $\mathcal{R}_{c,u}^* = \mathcal{R}_{c,u}^{\max}$ whenever
    $\overline{\Gamma}_{c,u} = \max_{k \in \mathcal{U}} \{\overline{\Gamma}_{c,k}\}$.
- **Statement discrepancies**:
  1. **Bilinear SCA surrogate (`Eqs. (45a)`, `(45c)`)**: Because both $\rho_c$ and $\mathscr{E}_u$ are optimization variables in $\widetilde{\mathcal{P}}4$, the product term $-\rho_c \mathscr{E}_u$ has indefinite Hessian and is not jointly concave in $(\rho_c, \mathscr{E}_u)$ (it is concave in $\rho_c$ for fixed $\mathscr{E}_u$, and requires a difference-of-squares / second-order cone reformulation $\rho_c \mathscr{E}_u = \frac{1}{4}((\rho_c + \mathscr{E}_u)^2 - (\rho_c - \mathscr{E}_u)^2)$ or variable substitution to be jointly convex). In addition, `Eq. (44)` bounds the high-SINR approximation $\overline{\Gamma}_{c,u} > \Gamma_{c,u}$ rather than the exact closed-form SINR $\Gamma_{c,u}$.
  2. **Per-user common-rate upper bound (`Eq. (53)`)**: Defining $\mathcal{R}_{c,u}^{\max} = \max\{\mathcal{R}_c - \mathcal{R}_{p,u}^*, 0\}$ and assigning it to every user achieving $\max_k \overline{\Gamma}_{c,k}$ violates the simplex sum constraint $\sum_{u \in \mathcal{U}} \mathcal{R}_{c,u} = \mathcal{R}_c$ whenever ties occur (and even for a unique maximizer $u^*$, the simplex-feasible excess is $\mathcal{R}_c - \sum_{k \neq u^*} \mathcal{R}_{c,k}^{\min}$, as written in `Eq. (54a)`, rather than $\max\{\mathcal{R}_c - \mathcal{R}_{p, u^*}^*, 0\}$).
- **Lean counterexamples**:
  - `Papers.arxiv_2402_16027.not_concaveOn_scaRatioSurrogate` (`Subproblems.lean`): proves that
    $(\rho, \mathscr{E}) \mapsto \frac{2\rho}{\mathscr{E}^{[t]}} - \frac{\rho\mathscr{E}}{(\mathscr{E}^{[t]})^2}$
    at $\mathscr{E}^{[t]} = 1$ is not concave on $(0, \infty)^2$ (evaluated at $(1, 3)$ and $(3, 1)$).
  - `Papers.arxiv_2402_16027.closedFormCommonSINR_lt_approxCommonSINR` (`Subproblems.lean`):
    proves $\Gamma_{c,u} < \overline{\Gamma}_{c,u}$ for positive power and channel gain.
  - `Papers.arxiv_2402_16027.exists_literal_eq53_infeasible` (`Subproblems.lean`): exhibits
    $U = 2$ symmetric users with $\mathcal{R}_c = 2$ and $\mathcal{R}_{p,0}^* = \mathcal{R}_{p,1}^* = 0$,
    where $u \mapsto \max\{\mathcal{R}_c - \mathcal{R}_{p,u}^*, 0\}$ sums to $4 \neq 2$.
- **Amended statements**:
  - `Papers.arxiv_2402_16027.scaRatioSurrogate_le_div`,
    `Papers.arxiv_2402_16027.exact_sinr_sca_lower_bound`, and
    `Papers.arxiv_2402_16027.exists_feasible_p4_of_subproblem1` (`Subproblems.lean`): establish
    global minorization $\le \rho/\mathscr{E}$ and exact closed-form SINR lower bounding via the
    noise-augmented bound $\mathscr{E}_u \ge \sum_k \rho_{p,k} + (\kappa_u \Psi)^{-1}$.
  - `Papers.arxiv_2402_16027.p7OptimalSplit_feasible` and
    `Papers.arxiv_2402_16027.p7OptimalSplit_optimal` (`Subproblems.lean`): select a single
    maximizer $u^* \in \arg\max_u (1 - \varepsilon_{c,u}(\mathcal{R}_c))$ and assign
    $\mathcal{R}_{c, u^*}^* = \mathcal{R}_c - \sum_{k \neq u^*} \mathcal{R}_{c,k}^{\min}$, restoring
    exact feasibility and global LP optimality for $\widetilde{\mathcal{P}}7$.

---

### 8. Objective Convergence vs. Local Optimality and Antenna-Search Branching (`Section III-G`, `Theorem 2`, `Algorithm 2`, `Eqs. (55)`–`(58)`)

- **Compiled source location (`arXiv:2402.16027v1`)**: `Section III-G`, `Theorem 2` (lines 951–953),
  proof (`Eqs. (55)`–`(58)`, lines 957–1005), and `Algorithm 2` (lines 1021–1053).
- **Statement discrepancies**:
  1. **Objective convergence vs. primal local optimality (`Theorem 2`, `Eqs. (55)`–`(58)`)**:
     `Theorem 2` states that the JPRT alternating algorithm *"eventually converges to a local
     optimum"*, whereas `Eqs. (55)`–`(58)` establish only monotone nondecrease of the objective
     value $\mathcal{T}$ across alternating rate-splitting and power-allocation updates. Because
     `Eqs. (55)`–`(58)` only enforce objective nondecrease rather than block optimality or strict
     ascent across coupled blocks (and in particular admit constant iterate sequences), objective
     convergence alone does not imply primal convergence to a local maximum of
     $\widetilde{\mathcal{P}}2$.
  2. **Outer 1D search initialization and branching (`Algorithm 2`, lines 1025 and 1044–1049)**:
     `Algorithm 2` initializes $N_T^{\min} = 0$ (where zero transmit antennas lies outside the
     active-transmission domain $N_T \ge 1$) and updates $[LB, UB]$ by branching on
     `Convergence-2 Unsatisfied` rather than comparing objective values at candidate antenna
     counts.
- **Lean counterexample**:
  - `Papers.arxiv_2402_16027.exists_jprtAlternateSeq_not_local_optimum`
    (`MultipleAccessComparison.lean`): exhibits this proof gap by constructing a feasible
    allocation $x_0$ on `table1NetworkParams`, a constant iterate sequence in `JPRTAlternateSeq`
    (admitted by `JPRTAlternateSeq` because `Eqs. (55)`–`(58)` only enforce objective nondecrease
    rather than block optimality) whose objective converges to `p2Objective ... x_0`, and an
    explicit feasible family $x_\delta$ ($0 < \delta < 1/16$) arbitrarily close to $x_0$
    (`commonRate`, `privateRate`, and `power` unchanged; `userCommonRate` shifted by $\pm\delta$
    from user $1$ at $75\text{ m}$ to user $0$ at $45\text{ m}$) with strictly larger total ETR
    `p2Objective ... x_0 < p2Objective ... (x_δ)`.
- **Amended statements**:
  - `Papers.arxiv_2402_16027.theorem2_jprt_etr_monotone`,
    `Papers.arxiv_2402_16027.theorem2_jprt_etr_bddAbove`,
    `Papers.arxiv_2402_16027.theorem2_jprt_etr_converges`, and
    `Papers.arxiv_2402_16027.theorem2_jprt_finite_termination` (`JPRTConvergence.lean`): prove
    monotone nondecrease, uniform Shannon capacity upper-boundedness, convergence of the total ETR
    sequence, and finite-step $\epsilon$-termination.
  - `Papers.arxiv_2402_16027.exists_optimal_numTx_on_Icc` (`JPRTConvergence.lean`): proves exact
    discrete maximization over $N_T \in [N_T^{\min}, N_T^{\max}]$ for $1 \le N_T^{\min} \le
    N_T^{\max}$.

## Source & Attribution

- **Title**: *Enhancing xURLLC with RSMA-Assisted Massive-MIMO Networks: Performance Analysis and Optimization*
- **Author(s)**: Yuang Chen, Hancheng Lu, Chenwu Zhang, Yansha Deng, Arumugam Nallanathan
- **Copyright**: Copyright © 2024 Yuang Chen, Hancheng Lu, Chenwu Zhang, Yansha Deng, Arumugam Nallanathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16027 (`arXiv:2402.16027v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Overview

This formalization covers the analytical system model, channel-expectation calculus, closed-form
SINR derivation, joint resource-allocation problem formulation, decoupled subproblem convexity
analysis, alternating-optimization convergence proof, and interference-limited multiple-access
comparison of `arXiv:2402.16027v1` (`arXiv_RSMA_mMIMO_xURLLC.tex`):

1. **System Model & Finite-Blocklength Rates (`Section II`, `Section III-A`)**:
   Uplink orthogonal pilot training, Bayesian minimum mean-square error (MMSE) channel estimation
   optimality on product Gaussian measures, linear zero-forcing (ZF) private precoding and weighted
   matched-filter common precoding, common/private/failed-SIC SINRs, and finite-blocklength (FBL)
   normal-approximation decoding error probabilities (DEPs) and effective transmission rates (ETRs).
2. **Annular Cell Expectations (`Section III-B`, `Lemma 1`, `Appendix A`)**:
   Uniform spatial user distribution on a two-dimensional annular cell $\{x \in \mathbb{R}^2:
   R_{\min} \le \Vert x \Vert \le R_{\max}\}$, polar-coordinate radial integration, closed-form
   evaluations of $\widetilde{\Pi}_1, \widetilde{\Pi}_2^{\mathrm{approx}}, \widetilde{\Pi}_3,
   \widetilde{\Pi}_4, \widetilde{\Pi}_5$, and sharp high-SNR / low-SNR asymptotic limits.
3. **Closed-Form RSMA SINRs (`Section III-B`, `Theorem 1`)**:
   Exact fourth-order Gaussian moment evaluation for independent Rayleigh fading and pilot noise
   via Wick's theorem, closed-form SINR expressions $\Gamma_{c,u}, \Gamma_{p,u},
   \widehat{\Gamma}_{p,u}$, and high-SINR interference-limited limits $\overline{\Gamma}_{c,u},
   \overline{\Gamma}_{p,u}, \overline{\Gamma}_{p,u}^{\mathrm{SIC}}$.
4. **Joint Problem Formulation & Optimality (`Section III-A–C`, `Lemma 2`, `Corollary 1`)**:
   Optimization problems $\mathcal{P}1$, $\mathcal{P}2$, and $\widetilde{\mathcal{P}}2$, strict
   monotonicity of FBL DEPs in blocklength $N_d$, transmit power $\rho$, and rate $R$ (`Lemma 2`),
   and active-constraint / $N_p = N_T$ pilot-length reduction conditions (`Corollary 1`).
5. **Decoupled Power Allocation & Rate Splitting (`Section III-D–E`, `Lemmas 3–5`)**:
   `Subproblem I` ($\widetilde{\mathcal{P}}2$-I), homogeneous multi-antenna normal-argument
   concavity and hypograph convexity (`Lemma 3`), successive convex approximation (SCA) ratio
   minorization and $\widetilde{\mathcal{P}}4$ feasibility; `Subproblem II`
   ($\widetilde{\mathcal{P}}2$-II), strict concavity of private ETR (`Lemma 4`), linear programming
   optimality of per-user common-rate splitting ($\widetilde{\mathcal{P}}7$), and strict concavity
   of the reduced common-rate problem $\widetilde{\mathcal{P}}8$ (`Lemma 5`).
6. **JPRT Convergence & Multiple-Access Comparison (`Section III-F–G`, `Section IV`, `Theorem 2`)**:
   Monotone nondecrease, uniform ETR upper bound, convergence, and finite-step $\epsilon$-termination
   of the JPRT alternating optimization sequence (`Theorem 2`), constructive existence of JPRT
   trajectories, discrete 1D antenna optimization on $[N_T^{\min}, N_T^{\max}]$, formal proof of
   the two-user interference-limited `SDMA` rate ceiling ($\mathcal{R}_{\min} < N_R$), and joint
   intended-domain non-vacuity witnesses instantiated on the `Table I` two-user network benchmark.

**Scope boundary**: Numerical Monte Carlo curve generation, empirical convergence plots, and
interior-point solver runtime measurements in `Section IV` are simulation experiments rather than
mathematical theorems and are not formalized. All formalized declarations compile in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

---

## Module Guide

All declarations live in `namespace Papers.arxiv_2402_16027` and are re-exported by
[`Papers/arxiv_2402_16027.lean`](Papers/arxiv_2402_16027/).

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| [`SystemModel.lean`](Papers/arxiv_2402_16027/SystemModel.lean) | `Section II`, `Section III-A` (`Eqs. (1)`–`(22)`) | `NetworkParams`, `NetworkParams.IsValid`, `mmseLinearGain`, `mmseLinearGain_min_mse`, `zfPrecoderMatrix`, `commonPrecoder`, `commonSINR`, `privateSINR`, `commonDEP`, `commonMaxRate`, `commonETR`, `privateETR` |
| [`ChannelExpectations.lean`](Papers/arxiv_2402_16027/ChannelExpectations.lean) | `Section III-B`, `Lemma 1`, `Appendix A` (`Eqs. (24)`–`(27)`) | `annularCell`, `annularCellMeasure`, `integral_radial_annularCellMeasure`, `piTilde1`–`piTilde5`, `piTilde1_eq`, `piTilde2Approx_eq`, `piTilde3_zero_height_eq`–`piTilde5_zero_height_eq`, `tendsto_sq_mul_piTilde4_atTop`, `tendsto_piTilde5_nhdsGT_zero` |
| [`ClosedFormSINR.lean`](Papers/arxiv_2402_16027/ClosedFormSINR.lean) | `Section III-B`, `Theorem 1` (`Eqs. (28)`–`(37)`) | `psiFactor`, `closedFormCommonSINR`, `closedFormPrivateSINR`, `closedFormPrivateSINRFailedSIC`, `approxCommonSINR`, `approxPrivateSINR`, `theorem1_closedFormSINR_of_effectiveGain`, `rayleighCommonGain`, `commonPrecoder_rayleigh_secondMoment`, `commonPrecoder_rayleigh_signalVar`, `zfPrecoder_exact_csi_privateSINR` |
| [`ProblemFormulation.lean`](Papers/arxiv_2402_16027/ProblemFormulation.lean) | `Section III-A–C`, `Lemma 2`, `Corollary 1` (`Eqs. (23)`, `(38)`–`(39)`) | `RateSplitVars`, `PowerAllocVars`, `ResourceAllocVars`, `totalETR`, `IsFeasibleP1`, `IsFeasibleP2`, `IsFeasibleP2Tilde`, `lemma2_*`, `corollary1_pilot_length_reduction`, `corollary1_common_split_active`, `corollary1_private_reliability_active` |
| [`Subproblems.lean`](Papers/arxiv_2402_16027/Subproblems.lean) | `Section III-D–E`, `Lemmas 3–5`, `Appendices D–F` (`Eqs. (40)`–`(54)`) | `IsFeasibleSubproblem1`, `lemma3_homogeneous_normalArg_strictConcaveOn`, `scaRatioSurrogate_le_div`, `IsFeasibleP4`, `exists_feasible_p4_of_subproblem1`, `lemma4_privateETR_strictConcaveOn`, `p7OptimalSplit_optimal`, `lemma5_p8_strictConcaveOn` |
| [`JPRTConvergence.lean`](Papers/arxiv_2402_16027/JPRTConvergence.lean) | `Section III-F–G`, `Algorithm 2`, `Theorem 2` (`Eqs. (55)`–`(58)`) | `JPRTAlternateSeq`, `totalETR_le_upperBound`, `theorem2_jprt_etr_monotone`, `theorem2_jprt_etr_bddAbove`, `theorem2_jprt_etr_converges`, `theorem2_jprt_finite_termination`, `exists_jprtAlternateSeq_of_feasible`, `exists_optimal_numTx_on_Icc` |
| [`MultipleAccessComparison.lean`](Papers/arxiv_2402_16027/MultipleAccessComparison.lean) | `Section III-G`, `Section IV`, `Table I`, `RSMA` vs. `SDMA` | `IsFeasibleSDMA`, `sdma_two_user_min_sinr_lt_one`, `sdma_two_user_infeasible_of_numRx_le_minRate`, `table1NetworkParams`, `exists_feasible_p2Tilde_table1`, `rsma_two_user_feasible_above_sdma_threshold`, `exists_jprtAlternateSeq_table1`, `exists_jprtAlternateSeq_not_local_optimum` |

---

## Formalization Conventions & Notation Notes

In addition to the mathematical statement discrepancies and repairs documented in
`## Formalization Notes`, the formalization resolves several minor notational and algorithmic
conventions in `arXiv:2402.16027v1`:

- **Dummy summation index in `Eq. (12)`**: In the definition of $\pi_u$, the summation index is
  printed as $u = 1, \dots, U$, colliding with the outer user index $u$; `piWeight` uses a distinct
  bound index so that $\pi_u$ is independent of $u$ and cancels in $\pi_u / \pi_k$ (`Eq. (11)`).
- **Precoder normalization factor $\theta$ in `Eqs. (13)`–`(16)`**: `Eq. (13)` includes the
  normalization scalar $\theta$ on the private-stream terms (`receivedSignal_rsma_eq`), whereas
  `Eqs. (14)`–`(16)` omit $\theta$ inside $\mathrm{Var}[\sqrt{\rho_{p,k}}\mathbf{g}_u^{(j)}
  \mathbf{w}_{p,k}s_{p,k}]$; `commonSINR`, `privateSINR`, and `privateSINRFailedSIC` match
  `Eqs. (14)`–`(16)` directly.
- **Inner summation index in `Eq. (36)`**: The inner sum in `Eq. (36)` is printed with $v \neq u$
  and $\widetilde{\Pi}_2$; `psiFactor` uses $v \neq k$ and $\widetilde{\Pi}_1$, matching the
  fourth-order Gaussian cross-user moment derivation.
- **Shannon-capacity domain in `Lemma 2` (`Eq. (B-1)`)**: Strict decrease of $\varepsilon_{c,u}$
  and $\varepsilon_{p,u}$ with respect to data blocklength $N_d > 0$ holds whenever the transmission
  rate lies strictly below the Shannon sum capacity $\sum_{j=1}^{N_R} \log_2(1 + \Gamma^{(j)})$
  (which is automatic in the xURLLC regime $\varepsilon \le \varepsilon_{\mathrm{th}} < 1/2$). In
  `Appendix B` (line 1400), the closing remark states that $\varepsilon_{p,u}$ "monotonically
  decreases" with $\mathcal{R}_{p,u}$, a typographic slip for strict increase (`Eq. (B-2)` and
  `lemma2_privateDEP_strictMono_rate`).
- **Survival-factor index and concavity phrasing in `Eq. (54a)`, `Lemma 4`, and `Lemma 5`**: In
  `Eq. (54a)`, the second survival factor carries index $k$ rather than the selected common-rate
  recipient $u^*$; `p8CommonObjective` uses $1 - \varepsilon_{c, u^*}(\mathcal{R}_c)$, matching
  `commonTotalETR` at `p7OptimalSplit`. In `Lemma 4` and `Lemma 5`, "strictly convex problem"
  refers to maximizing a strictly concave objective over a convex interval; `lemma5_p8_strictConcaveOn`
  establishes strict concavity on the feasible open interval $(\sum_{k \neq u^*}
  \mathcal{R}_{c,k}^{\min}, \mathcal{R}_c^\uparrow)$, which reduces to $(0, \mathcal{R}_c^\uparrow)$
  when $\mathcal{R}_{c,k}^{\min} = 0$ for all $k \neq u^*$.
- **Outer antenna search in `Algorithm 2` (`Theorem 2`)**: `Theorem 2` (`Eqs. (55)`–`(58)`)
  establishes monotone nondecrease and convergence of the objective value $\mathcal{T}$ along
  alternating updates (`theorem2_jprt_etr_monotone`, `theorem2_jprt_etr_converges`). In the
  pseudocode of `Algorithm 2` (lines 1025 and 1044–1049), the lower antenna bound is initialized at
  $N_T^{\min} = 0$ rather than $N_T^{\min} = 1$, and the interval update branches on the inner-loop
  convergence flag rather than comparing objective values across candidate antenna counts;
  `exists_optimal_numTx_on_Icc` formalizes exact discrete maximization over $[N_T^{\min}, N_T^{\max}]$.
