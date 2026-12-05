# Control of High-Dimensional Collective Dynamics by Deep Neural Feedback Laws and Kinetic Modelling

Lean 4 formalization of Giacomo Albi, Sara Bicego, and Dante Kalise,
*Control of high-dimensional collective dynamics by deep neural feedback laws and kinetic modelling*
(`arXiv:2404.02825v2`, dated `2025-07-14`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2404_02825`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Giacomo Albi, Sara Bicego, and Dante Kalise, *Control of high-dimensional collective dynamics by
deep neural feedback laws and kinetic modelling* (`arXiv:2404.02825v2`, dated `2025-07-14`,
`main.tex`). Each entry cites the exact compiled TeX location and
version, states the discrepancy and its adjusted formulation in factual terms, and identifies the compiling
Lean 4 counterexample.

---

### 1. Sign of the Transport Pairing in Appendix A, Step 1 (`\eqref{weak_form}`)

- **Source location**: `main.tex`, line 1217 (`\label{weak_form}`, `arXiv:2404.02825v2`).
- **Note**: For the Boltzmann equation `\eqref{boltzmann}`,
  $$\partial_t f(t,x,v) + v \cdot \nabla_x f(t,x,v) = \lambda \mathcal{Q}_{\eta,u}(f,f)(t,x,v),$$
  testing against $\varphi \in C_0^2(\mathbb{R}^d \times \mathbb{R}^d)$ and integrating by parts in
  $x$ flips the sign of the spatial transport term ($\int (v \cdot \nabla_x f)\,\varphi = -\int f (v \cdot \nabla_x \varphi)$). Line 1217 writes
  $$\frac{d}{dt}\langle f, \varphi \rangle + \langle f, v \cdot \nabla_x \varphi \rangle = \lambda \langle \mathcal{Q}_{\eta,u}(f,f), \varphi \rangle,$$
  whereas the correct weak formulation is
  $$\frac{d}{dt}\langle f, \varphi \rangle - \langle f, v \cdot \nabla_x \varphi \rangle = \lambda \langle \mathcal{Q}_{\eta,u}(f,f), \varphi \rangle$$
  (which is also used in Step 3 at line 1257 when integrating back to strong form).
- **Counterexample and formalization**:
  `Papers.arxiv_2404_02825.errata_weak_form_sign_counterexample` in
  `Papers/arxiv_2404_02825/Errata.lean` constructs a compactly supported $C_c^\infty$ free-transport
  solution `errataTransportSol` ($\lambda = 0$, solving $\partial_t f + v \cdot \nabla_x f = 0$) and
  a $C_c^\infty$ test function `errataTransportTest` on `PhaseSpace 1`, proving
  `d/dt ⟨f, φ⟩ - ⟨f, v · ∇_x φ⟩ = 0` while `0 < d/dt ⟨f, φ⟩ + ⟨f, v · ∇_x φ⟩`.

---

### 2. Second-Order Taylor Remainder Formula in Appendix A (`\eqref{eq:app_reminder1}` and `\eqref{eq:app_reminder4}`)

- **Source location**: `main.tex`, lines 1237–1238 and line 1289 (`\label{eq:app_reminder4}`, `arXiv:2404.02825v2`).
- **Note**: In Step 2, after expanding $\varphi(x,v') - \varphi(x,v)$ to first order in
  $v' - v = \eta F_\eta$, `\eqref{eq:app_reminder1}` writes the quadratic Taylor remainder as
  $$R^\varphi(\eta^2) = \sum_{i,j=1}^d \left(\partial_v^{(i,j)}\varphi(x,v) - \partial_v^{(i,j)}\varphi(x,\tilde v)\right)(v'-v)_i(v'-v)_j,$$
  and Remark `\eqref{eq:app_reminder4}` writes the analogous difference
  $\partial^{(i,j)}\Phi(s) - \partial^{(i,j)}\Phi(\tilde s)$ for the full-state expansion. For any
  function whose Hessian is locally constant (for instance a local quadratic), this difference
  vanishes identically even though the exact second-order remainder is nonzero. The Lagrange form
  required by Taylor's theorem (matching the $C/2$ estimate stated in Step 4, line 1268) is
  $$R^\varphi(\eta^2) = \frac{1}{2} \sum_{i,j=1}^d \partial_v^{(i,j)}\varphi(x,\tilde v)(v'-v)_i(v'-v)_j$$
  for some $\theta \in (0,1)$, and analogously $\frac{1}{2} D^2\Phi(\tilde s)[s'-s, s'-s]$ in the
  full-state case.
- **Counterexample and formalization**:
  `Papers.arxiv_2404_02825.errata_taylor_remainder_counterexample` in
  `Papers/arxiv_2404_02825/Errata.lean` uses a compactly supported $C_c^\infty$ test function
  `errataQuadBumpTest` equal to $\frac{1}{2}\|v\|^2$ near the origin and proves that the difference
  expression vanishes for every $\theta \in [0, 1]$ in both the velocity-only and full-state
  settings, whereas the true remainder equals $\frac{1}{8} \neq 0$ and agrees with the Lagrange
  formula `(1 / 2) * iteratedFDeriv ℝ 2 ...` for all $\theta \in [0, 1]$ (`velTaylorRemainder_eq_lagrange`,
  `fullStateVelTaylorRemainder_eq_lagrange` in `Papers/arxiv_2404_02825/GrazingLimit.lean`).

---

### 3. Double Time-Step Scaling in Algorithm 1 (`\ref{alg1}`) and Algorithm 2 (`\ref{alg_data}`)

- **Source location**: `main.tex`, line 610 and line 778 (`\label{alg_data}`, `arXiv:2404.02825v2`).
- **Note**: In Sections 4.2–4.3 and 5.3, the discrete-time semilinear system `\eqref{dyn_s}`
  already embeds the time step $\Delta t$ inside $A = \mathbb{I}_{4d} + \Delta t\, G(\mathbf{s})$
  and $B = \Delta t\, H(\mathbf{s})$, so that one discrete step `\eqref{semilinear}` / `\eqref{dyn_s}`
  is $\mathbf{s}' = A\mathbf{s} + B\mathbf{u}$ (also written consistently in Section 5.3 line 730 and
  Algorithm 3 line 817). Both Algorithm 1 (line 610) and Algorithm 2 (line 778), however, apply an
  extra Forward Euler wrapper $\mathbf{s}' \gets \mathbf{s} + \Delta t (A\mathbf{s} + B\mathbf{u})$,
  which rescales the identity part $\mathbb{I}_{4d}\mathbf{s}$ to $(1 + \Delta t)\mathbf{s}$ and
  shifts positions by $\Delta t x$ instead of $\Delta t v$.
- **Counterexample and formalization**:
  `Papers.arxiv_2404_02825.errata_alg1_double_euler_counterexample` in
  `Papers/arxiv_2404_02825/Errata.lean` (plus `alg1Step_vs_literal_zero_plant` in
  `Papers/arxiv_2404_02825/BinaryOptimalControl.lean`) exhibits a $d = 2$ Cucker–Smale binary
  state with $\Delta t = 1/10$ and unique pointwise stabilizing DSDRE solution where the repaired update
  `alg1Step` (`A *ᵥ s + B *ᵥ u`) reproduces `\eqref{tilde_din}` while `alg1LiteralStep` fails to match
  even the first position coordinate (`111 / 100 ≠ 11 / 10`).

---

### 4. Second-Agent State Variable in Test 1 Binary Sznajd Update

- **Source location**: `main.tex`, line 856 (`Section 6.1`, `arXiv:2404.02825v2`).
- **Note**: In the discrete-time binary Sznajd system (lines 854–857), the second-agent
  equation at line 856 prints
  $$x_*^{n+1} = x^n + \Delta t\bigl(\beta(1 - (x_*^n)^2)(x - x_*) + u_*^n\bigr)$$
  with $x^n$ instead of $x_*^n$ as the base state (compare line 850 above it). Consequently, even
  at an uncontrolled boundary pair $(x, x_*) = (1, -1)$ where $\beta(1 - x^2) = \beta(1 - x_*^2) = 0$,
  the literal formula jumps $x_*$ from $-1$ to $1$ in one step, whereas the symmetric Sznajd binary
  update uses $x_*^n + \Delta t(\cdots)$ and preserves $[-1, 1]^2$.
- **Counterexample and formalization**:
  `Papers.arxiv_2404_02825.sznajd_line856_counterexample` in
  `Papers/arxiv_2404_02825/NumericalModels.lean` proves that at $(x, x_*) = (1, -1)$ with $\beta = -1$,
  $\Delta t = 1/100$, and $u = u_* = 0$, `sznajdLiteralLine856Step` outputs `(1, 1)` whereas the
  repaired `sznajdBinaryEulerStep` fixes `(1, -1)` and leaves $[-1, 1]^2$ invariant for all
  $0 \le \Delta t \le 1/4$ (`sznajdBinaryEulerStep_mem_Icc_neg_one`).

---

### 5. Missing $1/2$ Factor in $Q$ in Test 2 Cost Operators (`\eqref{cost_operators}`)

- **Source location**: `main.tex`, line 956 (`\label{cost_operators}`, `arXiv:2404.02825v2`).
- **Note**: The Test 2 Cucker–Smale objective `\eqref{cscost}` (line 924) includes an overall
  factor of $\frac{1}{2}$ multiplying both the consensus penalty $\|v - \bar v\|^2 + \|v_* - \bar v\|^2$
  and the control penalty $\gamma \|\mathbf{u}\|^2$. In `\eqref{cost_operators}` (line 956), this
  factor is kept in $R = \frac{\gamma}{2}\mathbb{I}_{2d}$ but omitted from
  $Q = \mathbb{I}_{2d} + M^\top M - 2M = \mathbb{I}_{2d} - M$. Because $\bar v = (v + v_*)/2$ yields
  $\|\mathbf{v} - M\mathbf{v}\|^2 = \mathbf{v}^\top(\mathbb{I}_{2d} - M)\mathbf{v}$, the matrix
  representing `\eqref{cscost}` in quadratic form `\eqref{ocp}` alongside $R = \frac{\gamma}{2}\mathbb{I}_{2d}$
  is $Q = \frac{1}{2}(\mathbb{I}_{2d} + M^\top M - 2M) = \frac{1}{2}(\mathbb{I}_{2d} - M)$.
- **Counterexample and formalization**:
  `Papers.arxiv_2404_02825.consensus_cost_operators_counterexample` and
  `csStageCost_eq_infHorizonQuadStageCost` in `Papers/arxiv_2404_02825/NumericalModels.lean` prove
  the exact quadratic correspondence for $Q = \frac{1}{2}(1 - M)$ and show that at $d = 15$,
  $\gamma = 1/100$, `v ≠ v_*`, literal `Q_lit` with `R_lit = (γ / 2) • 1` differs from
  `\eqref{cscost}` by $\frac{1}{4}\|v - v_*\|^2 > 0$.

---

### 6. Consensus DSDRE Positivity and Stabilizability Assumption (`\eqref{dsdre}`)

- **Source location**: `main.tex`, line 598 (Section 4.3, `arXiv:2404.02825v2`).
- **Note**: Section 4.3 (line 598) assumes that the frozen DSDRE `\eqref{dsdre}` admits a
  positive-definite matrix $\Pi \succ 0$ on $\mathbb{R}^{n \times n}$. For the second-order binary
  consensus control problems of Sections 5.3, 6.2 (`\eqref{cost_operators}`), and 6.3 (line 1103),
  the state is $\mathbf{s} = (x, x_*, v, v_*) \in \mathbb{R}^{4d}$ and the quadratic cost weight
  $Q = \operatorname{diag}(0_{2d}, \frac{1}{2}(\mathbb{I}_{2d} - M))$ penalizes only velocity
  differences $v - v_*$. Because position offsets $(e_0, e_0, 0, 0)$ satisfy $A z = z$ and $Q z = 0$,
  no positive-definite ($\Pi \succ 0$) solution of `\eqref{dsdre}` and no Schur-stabilizing DARE
  solution (`IsStabilizingDARE`) exists on $\mathbb{R}^{4d}$; similarly, on the reduced $2d$
  velocity subsystem, synchronized nonzero velocities $(e_0, e_0)$ satisfy $A_v z = z$ and $Q_v z = 0$,
  precluding any `IsStabilizingDARE` solution on $\mathbb{R}^{2d}$. Instead, the rank-deficient
  positive-semidefinite matrix `consensusBinaryRiccatiSol` ($\Pi = \operatorname{diag}(0_{2d}, \pi_{\Delta t}(\mathbb{I}_{2d} - M)) \succeq 0$)
  solves the algebraic DARE `\eqref{dsdre}` exactly, preserves mean velocity, contracts $v - v_* \to 0$
  geometrically, and uniquely minimizes the infinite-horizon consensus cost.
- **Counterexample and formalization**:
  `Papers.arxiv_2404_02825.errata_dsdre_consensus_not_posDef_not_stabilizing` in
  `Papers/arxiv_2404_02825/Errata.lean` (built on `fromBlocks_not_posDef_of_riccatiStep`,
  `binaryFull_not_isStabilizingDARE`, `binaryVelocity_consensus_not_isStabilizingDARE`, and
  `binaryFull_consensus_optimal` in `Papers/arxiv_2404_02825/ConsensusDARE.lean`) disproves both
  $\Pi \succ 0$ and `IsStabilizingDARE` on the genuine $d = 2$ Cucker–Smale consensus system (and
  similarly on the $d = 15$ Test 2 and $d = 3$ Test 3 systems in `NumericalModels.lean`) while
  establishing existence, geometric consensus contraction, and infinite-horizon optimality for
  `consensusBinaryRiccatiSol ⪰ 0`.

---

### 7. Mean-Field Cost and Interaction Integrand Arguments in Section 6.1 (`\eqref{test0mf}`, Line 840)

- **Source location**: `main.tex`, lines 834 and 840 (Section 6.1, `arXiv:2404.02825v2`).
- **Note**: In Test 1 (Sznajd opinion model on $\Omega = [-1, 1]$), line 834 prints the
  mean-field cost integrand with an unbound variable $f(t, x_*)\,dx\,dt$ instead of $f(t, x)\,dx\,dt$,
  and line 840 prints the mean-field interaction operator as
  $$\mathcal{P}[f](t, x) = \int_\Omega P(x, x_*)(x_* - x) f(t, x)\,dx_*$$
  with $f(t, x)$ instead of $f(t, x_*)$ (compare `\eqref{operator}` at line 149). Using $f(t, x)$
  causes the integral to depend only on the mean of the domain $\Omega$ rather than the first
  moment of $f(t, \cdot)$.
- **Counterexample and formalization**:
  `Papers.arxiv_2404_02825.sznajd_line834_line840_counterexample` in
  `Papers/arxiv_2404_02825/Errata.lean` compares `sznajdLiteralLine840Op` against the repaired
  `sznajdMeanFieldOp` on the smooth probability density $f(t, x) = (x + 1)/2$ over $\Omega = [-1, 1]$
  with $\beta = -1$ (showing `0 ≠ -1 / 3` at $x = 0$ and `9 / 16 ≠ 1 / 8` at $x = 1/2$), and shows
  that `sznajdLiteralLine834Cost` depends on the unbound parameter $x_*$ (`7 / 10` at $x_* = 1$ vs
  `0` at $x_* = -1$), differing from `sznajdMeanFieldCost = 7 / 20`.

---

### 8. Position Interaction Block Indexing in Test 3 (`lines 1096–1101`)

- **Source location**: `main.tex`, lines 1096–1101 (Section 6.3, `arXiv:2404.02825v2`).
- **Note**: Section 6.3 declares the stacked agent-pair state
  $\mathbf{s} = (x, x_*, v, v_*) \in \mathbb{R}^{4d}$ (line 1084), for which the position-coupling
  submatrix $A_x \in \mathbb{R}^{2d \times 2d}$ in `\eqref{morsedyn}` is the Kronecker block
  $\begin{pmatrix}-P_x & P_x \\ P_x & -P_x\end{pmatrix} \otimes \mathbb{I}_d$ (`binaryInteractionBlock`),
  pairing index $i$ with $i \pm d$. Lines 1096–1101 instead write $[A_x]_{i,j}$ with an unbound
  index variable $m$ and adjacent off-diagonals $j = i + 1$ ($m$ odd) and $j = i - 1$ ($m$ even),
  which corresponds to interleaved coordinates $(x_1, x_{*1}, \dots, x_d, x_{*d})$ rather than the
  stacked coordinates $(x, x_*)$ used in line 1084 and $A_v$ at line 1103. When applied to stacked
  vectors $(x, x_*)$, the literal tridiagonal formula couples spatial coordinates within the same
  agent and fails to annihilate identical positions $x = x_*$.
- **Counterexample and formalization**:
  `Papers.arxiv_2404_02825.quasiMorse_ax_literal_counterexample` in
  `Papers/arxiv_2404_02825/Errata.lean` evaluates the literal block `quasiMorseAxLiteralStacked` at
  the $d = 3$ Test 3 parameters ($C = 3/5$, $p = 3/2$, $l = 1/2$, $x = (1, 0, 0)$, $x_* = 0$,
  $P_x < 0$) on the synchronized vector `(e₀, e₀)`: the repaired `binaryInteractionBlock` maps
  `(e₀, e₀)` to `0`, whereas `quasiMorseAxLiteralStacked` produces `-P_x ≠ 0` at index `(0, 0)` and
  `P_x ≠ 0` at `(0, 1)`.

## Source & Attribution

- **Title**: *Control of high-dimensional collective dynamics by deep neural feedback laws and kinetic modelling*
- **Author(s)**: Giacomo Albi, Sara Bicego, Dante Kalise
- **Copyright**: Copyright © 2025 Giacomo Albi, Sara Bicego, Dante Kalise (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02825 (`arXiv:2404.02825v2`); arXiv math.OC (`2025-07-14`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every formalizable mathematical definition, lemma, theorem, remark, algorithm, complexity
comparison, and numerical model in `main.tex` (`arXiv:2404.02825v2`,
Sections 1–6 and Appendices A–B) is formalized under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`s.

- **Included**: Microscopic $N$-agent ODEs, momentum conservation, variance dissipation, mean-field
  interaction/control operators, controlled Boltzmann and Povzner–Boltzmann weak forms, full-state
  kinetic equivalence, the grazing collision limit (both weak and strong PDE forms, Lagrange Taylor
  remainder bounds, integration by parts, and the full-state remark), operator-splitting free
  transport, probability-density preservation of the Forward Euler Boltzmann scheme, symmetric
  Nanbu DSMC algorithms, infinite-horizon Bellman verification, DARE/LQR optimality, Remark 4.1
  closed-form binary CARE solution and $\Delta t \to 0^+$ Riccati/gain limits, semilinear DSDRE
  existence and uniqueness, consensus-subspace DSDRE fixed-point existence, velocity contraction,
  and optimality, feedforward/LSTM/hybrid neural feedback architectures, MSE/RMSE losses, `elu`
  regularity, unconditional $4d$ binary controllability, block DARE reduction, linear parameter
  scaling, and Tests 1–3 (Sznajd, Cucker–Smale, quasi-Morse).
- **Consensus DSDRE note**: For the second-order binary consensus cost $Q = \operatorname{diag}(0_{2d}, \frac{1}{2}(\mathbb{I}_{2d} - M))$
  in Sections 5.3 and 6.2–6.3, neither the $4d$ state-space pair nor the $2d$ velocity subsystem
  admits a positive-definite ($\Pi \succ 0$, `main.tex` line 598) or full-state Schur-stabilizing
  DARE solution (`IsStabilizingDARE`), because position shifts and synchronized nonzero velocities
  are unpenalized unit-eigenvalue modes. Instead, the positive-semidefinite consensus matrix
  `consensusBinaryRiccatiSol` ($\Pi \succeq 0$) and the Loewner limit `loewnerLim` solve the
  algebraic DSDRE fixed-point equation exactly, drive $v^k - v_*^k \to 0$ geometrically, and
  uniquely attain the minimal infinite-horizon consensus cost.
- **Excluded**: Empirical MATLAB CPU timings, Adam training trajectories, and simulated PDE plot
  metrics in Sections 5–6 are experimental observations rather than mathematical theorems; the
  underlying deterministic dynamical, optimal-control, algebraic, and complexity statements in those
  sections are fully formalized.
- **Discrepancies**: Eight statement-level discrepancies identified in `arXiv:2404.02825v2` during
  formalization are documented with compiling Lean counterexamples and adjusted formulations in
  `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Module | Key Formalized Declarations |
|:--- |:--- |:--- |
| Sec. 1, 2.1, 2.3 | `Papers/arxiv_2404_02825/BinaryDynamics.lean` | `PhaseSpace`, `IsMicroscopicTraj`, `meanVelocity_microscopic_eq`, `antitone_velocityVariance_microscopic`, `meanFieldInteractionOp`, `boltzmannOp`, `weakBoltzmannPairing`, `povznerWeakPairing`, `integral_boltzmannOp_mul_eq_weakBoltzmannPairing`, `fullStateWeakDriftPairing_eq_phaseSpace` |
| Sec. 2.2, App. A | `Papers/arxiv_2404_02825/GrazingLimit.lean` | `grazingKernel`, `velTaylorRemainder_eq_lagrange`, `abs_velTaylorRemainder_le`, `abs_grazingRemainder_le`, `tendsto_inv_mul_weakBoltzmannPairing`, `grazing_collision_limit`, `grazing_collision_limit_strong`, `tendsto_inv_mul_fullStateWeakBoltzmannPairing`, `witness_grazing_collision_limit` |
| Sec. 3, App. B | `Papers/arxiv_2404_02825/MonteCarloNanbu.lean` | `freeTransportEquiv`, `measurePreserving_freeTransportEquiv`, `boltzmannLoss_eq_totalMass_mul`, `integral_boltzmannGain_eq_one`, `eulerBoltzmannStep_isProbDensity`, `binaryEulerPair_sq_dist_eq`, `nanbuAlgBStep`, `nanbuFullStateStep`, `meanVelocity_nanbuAlgBStep`, `velocityVariance_nanbuAlgBStep_le` |
| Sec. 4, Rmk. 4.1 | `Papers/arxiv_2404_02825/BinaryOptimalControl.lean` | `bellman_verification`, `bellman_lqrValueAnsatz_of_isStabilizingDARE`, `infHorizonQuadCost_lqr_eq_iff_of_isStabilizingDARE`, `posDef_binaryCareSol`, `binaryCareSol_solve_dare_ex`, `isStabilizingCARE_binaryCareSol`, `tendsto_riccatiStep_sub_div_dt_binary1st`, `tendsto_lqrGain_binary1st`, `existsUnique_sdre_of_observable`, `alg1Step` |
| Sec. 4.2–4.3, 5.3, 6.2 | `Papers/arxiv_2404_02825/ConsensusDARE.lean` | `no_isStabilizingDARE_of_fixed_zeroCost`, `fromBlocks_not_posDef_of_riccatiStep`, `binaryFull_not_isStabilizingDARE`, `binaryVelocity_consensus_not_isStabilizingDARE`, `consensusRiccatiScalar_riccati`, `consensusBinaryRiccatiSol`, `abs_consensusClosedLoopCoeff_lt_one`, `sdreFeedback_binaryFull_consensus_eq`, `exists_loewnerLim_riccatiStep_of_isControllable`, `binaryFull_consensus_optimal`, `witness_binaryFull_consensus_dsdre_alg1` |
| Sec. 5.1–5.3, `elu` | `Papers/arxiv_2404_02825/NeuralFeedback.lean` | `MixedActFNN`, `LSTMCell`, `HybridLSTMNet`, `elu`, `contDiff_one_elu`, `not_contDiff_two_elu`, `empiricalMSE_eq_dataLoss`, `binaryFullStateMat_mulVec_add_eq`, `reachableSubmoduleUpTo_two_binaryFullStateMat`, `isControllable_binaryFullStateMat`, `riccatiIter_binaryFull_eq_fromBlocks`, `lqrGain_binaryFull_eq_fromCols`, `pairAvgProjMat`, `posSemidef_consensusQMat` |
| Sec. 5.3, Sec. 6 | `Papers/arxiv_2404_02825/NumericalModels.lean` | `syntheticDataSample_snd_eq_tilde_din`, `lstmCell_paramCount_le_oneHiddenFNN_fourMul`, `tendsto_paramCount_div_linear`, `mcBoltzmannControlStep_eq_binaryStep`, `sum_vel_mcBoltzmannControlStep_zero_eq`, `sznajdBinaryEulerStep_mem_Icc_neg_one`, `norm_sq_consensus_add_eq`, `csStageCost_eq_infHorizonQuadStageCost`, `witness_cs_test2_consensus_dare`, `hasFDerivAt_morsePotential_sub`, `isControllable_quasiMorseDisc`, `witness_quasiMorse_test3`, `witness_quasiMorse_test3_consensus` |
| App. A, Sec. 4.3, 5.3, 6.1–6.3 | `Papers/arxiv_2404_02825/Errata.lean` | `errata_weak_form_sign_counterexample`, `errata_taylor_remainder_counterexample`, `errata_alg1_double_euler_counterexample`, `errata_dsdre_consensus_not_posDef_not_stabilizing`, `sznajd_line834_line840_counterexample`, `quasiMorse_ax_literal_counterexample` |
| All sections | `Papers/arxiv_2404_02825.lean` | Public umbrella importing all eight modules |

## Upstream Carriers & Verification

Built directly on canonical Euclidean spaces (`EuclideanSpace ℝ (Fin d)`), Lebesgue integration and
divergence theorems (`Mathlib`), hyperbolic activations (`TauCeti`), and neural-network,
controllability, Riccati, and Hurwitz stability libraries (`PaperLib`). Verified with zero `sorry`s
and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2404_02825'
lake exe axioms --module 'Papers.arxiv_2404_02825'
```
