# Formalization of `arXiv:2412.16163v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the predefined-time distributed zero-gradient-sum optimization theory in
Renyongkang Zhang, Ge Guo, and Zeng-di Zhou, *Corrigendum to "Balance of Communication and
Convergence: Predefined-time Distributed Optimization Based on Zero-Gradient-Sum"*
(`arXiv:2412.16163v2`). All declarations live inside `namespace Papers.arxiv_2412_16163` and are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This note records three mathematical discrepancies identified during the Lean 4 formalization of
Renyongkang Zhang, Ge Guo, and Zeng-di Zhou, *Corrigendum to "Balance of Communication and
Convergence: Predefined-time Distributed Optimization Based on Zero-Gradient-Sum"*
(`arXiv:2412.16163v2`; `bare_jrnl_Final_Revised_SGN.tex`). All three
discrepancies occur in compiled statements and proofs under the paper's standing assumptions, have
formalized counterexamples on genuine carriers under standard Lean axioms, and admit sharp
amended conditions.

### 1. Theorem 1: Non-Convexity of the Jensen Step and Unscaled Coupling Gain

- **Source location**: `bare_jrnl_Final_Revised_SGN.tex`, Section IV-A, Theorem 1 (L728–731) and
  its Step 2 proof (L820–824); the same step is reused in the proof of Theorem 2 (L1001–1007).
- **Note**:
  1. At L820, the proof asserts that $u \mapsto \exp(u^p) u^{1-p}$ (written $f(z) = \exp(z^{2p}) z^{2(1-p)}$
     in the variable $z = \sqrt{u}$) is convex and applies Jensen's inequality in eq. (17) (L822–823)
     over the $N(N-1)$ off-diagonal pairs. For every $0 < p < 1/2$, the map
     $u \mapsto \exp(u^p) u^{1-p}$ is not convex on $[0, \infty)$ (its second derivative is negative
     near $0$), and the claimed Jensen inequality fails strictly on the unweighted path graph $P_N$
     for every $N \ge 3$ under a small single-vertex perturbation.
  2. The stated gain condition $c \ge \bar{\Psi} / (4 \lambda_2(\mathcal{L}))$ is itself
     insufficient to guarantee convergence within the predefined time $T_m$. On the unweighted
     four-node star graph $S_4$ ($\lambda_2(\mathcal{L}) = 1$, $E = 3$ undirected edges) with
     $1$-strongly-convex, $1$-smooth quadratic costs $f_i(z) = \frac{1}{2}\|z - b_i\|^2$ in
     $\mathbb{R}^1$, parameters $\eta = 1/100$, $p = 999/2000$, $T_m = 1$, and
     $c = 1/4 = \bar{\Psi} / (4 \lambda_2(\mathcal{L}))$, there exists a global $C^1$ solution of
     Algorithm 1 (eqs. (3a)–(3b)) starting on the zero-gradient-sum manifold
     ($s_i \equiv 0$) for which $x_1(t) \ne x^*$ for all $t \in [0, 101/100]$, so predefined-time
     optimization at $T_m = 1$ does not hold.
- **Formalized counterexamples** (`Papers/arxiv_2412_16163/CounterexampleThm1.lean`):
  - `Papers.arxiv_2412_16163.not_convexOn_exp_rpow_mul_rpow`
  - `Papers.arxiv_2412_16163.counterexample_jensen_step`
  - `Papers.arxiv_2412_16163.counterexample_theorem_PT_Algorithm`
- **Formalization**: Let $E$ be the number of undirected positive-weight edges of the graph
  (`undirectedEdgeCount A`), and define
  $$\kappa(E, p) = \begin{cases} 1, & E \le 1, \\ \dfrac{E^p \, p \ln E}{E^p - 1}, & E \ge 2, \end{cases}$$
  which satisfies $1 \le \kappa(E, p) \le \min(1 + p \ln E, E^p)$. Replacing the gain threshold by
  $$c \ge \kappa(E, p) \frac{\bar{\Psi}}{4 \lambda_2(\mathcal{L})}$$
  restores exact predefined-time convergence within $T_m$ for Algorithm 1
  (`Papers.arxiv_2412_16163.theorem_PT_Algorithm_repaired`, with exact recovery of the original
  bound at $N = 2$ in `theorem_PT_Algorithm_two_agents`, and simpler closed-form corollaries
  `theorem_PT_Algorithm_of_log_gain` and `theorem_PT_Algorithm_of_rpow_gain`). The same
  $\kappa(E, p)$ factor repairs the switching-topology extension
  (`theorem_PT_Algorithm_switching_repaired`), the disturbance-rejection extension
  (`theorem_PT_Algorithm_disturbance_repaired`), and the coupling gain $c$ in Theorem 2.

### 2. Theorem 2: Missing $\sqrt{n}$ Dimension Factor Under the $\ell_\infty$ Drift Bound

- **Source location**: `bare_jrnl_Final_Revised_SGN.tex`, Section IV-B:
  - Assumption 3 (L932–935);
  - Theorem 2 (L955–958) and its proof (L990 and L1000).
- **Note**:
  1. Assumption 3 imposes the coordinatewise ($\ell_\infty$) bound
     $\|\partial_t \nabla f_i(x_i, t)\|_\infty \le \omega$, whereas the proof (L990) bounds the Euclidean
     norm $\|\partial_t \nabla f_i(x_i, t)\|_2$ by $\omega$ without the dimension factor $\sqrt{n}$
     arising from $\|v\|_2 \le \sqrt{n}\,\|v\|_\infty$ on $\mathbb{R}^n$. (In addition, L1000
     compares $\sum_{i,j} \|\tilde{x}_i - \tilde{x}_j\|$ directly against
     $\sum_{i,j} a_{ij} \|\tilde{x}_i - \tilde{x}_j\|$ without restricting to graph edges; a
     spanning-tree estimate on connected graphs repairs that step cleanly with the sharper factor
     $N - 1$ in place of $2N$.)
  2. Because of the omitted $\sqrt{n}$ factor, Theorem 2 fails as stated even for $N = 2$ ($E = 1$,
     where $\kappa(1, p) = 1$). On the two-node complete graph $K_2$ ($\lambda_2(\mathcal{L}) = 2$,
     $\underline{a} = 1$) in dimension $n = 25$ with identical-Hessian costs having
     $\psi_i = \Psi_i = 1$, $\omega = 1$, $\eta = 1/2$, $p = 1/4$, $T_m = 1$,
     $c = 1/8 = \bar{\Psi} / (4 \lambda_2(\mathcal{L}))$, and
     $\mu = 4 = 2 N \omega \bar{\Psi} / (\underline{a} \underline{\psi})$, there exists a constant
     non-optimal trajectory that is simultaneously a classical (`IsAlg2ClassicalSol`) and Filippov
     (`IsAlg2FilippovSol`) solution of Algorithm 2 while remaining at a fixed positive distance
     $\delta > 0$ from $x^*(t) \equiv 0$ for all $t$, failing predefined-time, approximate, and
     asymptotic convergence.
- **Formalized counterexample** (`Papers/arxiv_2412_16163/CounterexampleThm2.lean`):
  - `Papers.arxiv_2412_16163.counterexample_theorem_PT_Algorithm_time_varying`
- **Adjusted formulations** (`Papers/arxiv_2412_16163/TimeVarying.lean`):
  1. Keeping Assumption 3's $\ell_\infty$ bound $\|\partial_t \nabla f_i(x_i, t)\|_\infty \le \omega$,
     requiring
     $$\mu \ge \frac{(N - 1)\sqrt{n}\,\omega\bar{\Psi}}{\underline{a}\underline{\psi}}
       \qquad\text{and}\qquad
       c \ge \kappa(E, p) \frac{\bar{\Psi}}{4 \lambda_2(\mathcal{L})}$$
     guarantees exact predefined-time tracking of $x^*(t)$ within $T_m$ for both Filippov and
     classical solutions (`theorem_PT_Algorithm_time_varying_filippov_repaired`,
     `theorem_PT_Algorithm_time_varying_classical_repaired`, and the paper-scaled corollary
     `theorem_PT_Algorithm_time_varying_paper_scaled_gain` with
     $\mu \ge 2 N \sqrt{n}\,\omega\bar{\Psi} / (\underline{a}\underline{\psi})$).
  2. Alternatively, strengthening Assumption 3 to the Euclidean $\ell_2$ bound
     $\|\partial_t \nabla f_i(x_i, t)\|_2 \le \omega$ (`IsIdenticalHessianTimeVaryingCostL2`)
     recovers the dimension-independent threshold
     $\mu \ge (N - 1)\omega\bar{\Psi} / (\underline{a}\underline{\psi})$ (and in particular the
     paper's $\mu \ge 2 N \omega\bar{\Psi} / (\underline{a}\underline{\psi})$) alongside
     $c \ge \kappa(E, p)\,\bar{\Psi} / (4 \lambda_2(\mathcal{L}))$
     (`theorem_PT_Algorithm_time_varying_l2_repaired`).

### 3. Remark 5: Unclipped Switch Singularities and Insufficiency for $\eta \ge 1/2$

- **Source location**: `bare_jrnl_Final_Revised_SGN.tex`, Section IV-A, Remark 5
  (L863–874, eq. (23)).
- **Note**:
  1. As written in eq. (23), the time-varying gains $k / (\eta T_m - t)$ and
     $c / ((1 - \eta) T_m - t)$ are stated without piecewise zeroing after $t = \eta T_m$ and
     $t = (1 - \eta) T_m$. Without switching the gains off at those horizons
     (`IsFreeWillUnclippedSol`), the denominators vanish and reverse sign: the consensus
     singularity forces $x_i((1 - \eta) T_m) = x_j((1 - \eta) T_m)$ for all $i, j$, while for
     $t_1 > \eta T_m$ no coordinate of $s_i(t_1)$ can be negative (finite-time blow-up) and any
     strictly positive coordinate $s_{i,l}(t_1) > 0$ diverges to $+\infty$ as $t \to \infty$
     (`unclipped_freeWill_no_sol_at_switch`).
  2. Even under the piecewise-switched formulation (`IsFreeWillSol`, zeroing the sliding gain for
     $t \ge \eta T_m$ and the consensus gain for $t \ge (1 - \eta) T_m$), Remark 5 allows any
     $0 < \eta < 1$. Whenever $\eta \ge 1/2$, $(1 - \eta) T_m \le \eta T_m$, so the consensus
     coupling shuts off before the zero-gradient-sum manifold $s_i = 0$ is reached at $\eta T_m$.
     On the two-node complete graph $K_2$ ($\lambda_2(\mathcal{L}) = 2$) with $1$-strongly-convex,
     $1$-smooth quadratic costs $f_0(z) = \frac{1}{2}\|z - 1\|^2$,
     $f_1(z) = \frac{1}{2}\|z + 1\|^2$ in $\mathbb{R}^1$ ($x^* = 0$), parameters $k = 1$,
     $\eta = 3/4$, $T_m = 1$, and $c = 1 \ge 1/4 = \bar{\Psi} / \lambda_2^2(\mathcal{L})$, there
     exists a global `IsFreeWillSol` trajectory for which agent $0$ remains frozen at a strictly
     positive constant $x_0(t) = x_0(1/4) > 0$ for all $t \ge 1/4$, failing predefined-time
     optimization at $T_m = 1$.
- **Formalized counterexamples** (`Papers/arxiv_2412_16163/FreeWillArbitraryTime.lean`):
  - `Papers.arxiv_2412_16163.counterexample_FreeWill_Algorithm`
  - `Papers.arxiv_2412_16163.unclipped_freeWill_no_sol_at_switch`
- **Adjusted formulation** (`Papers/arxiv_2412_16163/FreeWillArbitraryTime.lean`): Using the
  piecewise-switched gains (`freeWillSlidingGain`, `freeWillConsensusGain`) and restricting
  $\eta$ to $0 < \eta < 1/2$ (so $\eta T_m < (1 - \eta) T_m < T_m$) while retaining the paper's
  exact conditions $k \ge 1$, $T_m > 0$, and $c \ge \bar{\Psi} / \lambda_2^2(\mathcal{L})$
  guarantees exact convergence $x_i(t) = x^*$ for all $t \ge (1 - \eta) T_m$ and hence
  `AchievesPredefinedTimeOpt` at $T_m$ (`theorem_FreeWill_Algorithm_repaired`, inhabited by the
  closed-form $C^1$ witness `freeWill_repaired_witness`).

## Source & Attribution

- **Title**: *Corrigendum to "Balance of Communication and Convergence: Predefined-time Distributed Optimization Based on Zero-Gradient-Sum"*
- **Author(s)**: Renyongkang Zhang, Ge Guo, Zeng-di Zhou
- **Copyright**: Copyright © 2024 Renyongkang Zhang, Ge Guo, Zeng-di Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.16163 (`arXiv:2412.16163v2`); DOI: https://doi.org/10.1109/TCYB.2024.3498323; IEEE Transactions on Cybernetics (2024) 1-11
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Results

All formal mathematical definitions, preliminary lemmas, main theorems (with sharp repaired gain
thresholds accompanied by formal counterexamples to the unscaled bounds in `## Formalization Notes`),
extensions, and concrete non-vacuity witnesses from `bare_jrnl_Final_Revised_SGN.tex`
are formalized under standard Lean axioms:

- **Preliminaries (Sections II–III)**:
  - Finite-sum power inequalities (Lemma 1): `sum_rpow_ge_rpow_sum`,
    `sum_rpow_ge_card_rpow_mul_rpow_sum`.
  - Predefined-time Lyapunov stability criteria (Lemmas 2–3): `isTimeScaleFunc_gammaExp`,
    `eq_zero_of_gammaExp_deriv_le`, `settlingTime_le_of_gammaExp_lyapunov`,
    `isFixedTimeStableWith_of_gammaExp_lyapunov`, `eq_zero_of_expPow_deriv_le`,
    `settlingTime_le_of_expPow_lyapunov`, `isFixedTimeStableWith_of_expPow_lyapunov`.
  - Graph, cost, and optimization definitions (Assumptions 1–3, Definitions 1–2):
    `IsUndirectedConnectedWeight`, `IsStronglyConvexSmoothCost`,
    `IsIdenticalHessianTimeVaryingCost`, `IsGlobalOptTimeInvariant`, `IsGlobalOptTimeVarying`,
    `AchievesPredefinedTimeOpt`, `AchievesPredefinedTimeApproxOpt`.
- **Time-Invariant Predefined-Time Distributed Optimization (Section IV-A)**:
  - Counterexamples to the unscaled Theorem 1 proof step and gain threshold (`## Formalization Notes` §1):
    `not_convexOn_exp_rpow_mul_rpow`, `counterexample_jensen_step`,
    `counterexample_theorem_PT_Algorithm`.
  - Exact sliding-manifold reaching and zero-gradient-sum invariance (Step 1):
    `alg1_sliding_eq_zero`, `alg1_sum_grad_eq_sum_sliding`, `alg1_zero_gradient_sum`.
  - Amended Theorem 1 with the sharp edge-count factor `kappaFactor E p`:
    `theorem_PT_Algorithm_repaired`, `theorem_PT_Algorithm_two_agents`,
    `theorem_PT_Algorithm_of_log_gain`, `theorem_PT_Algorithm_of_rpow_gain`.
  - Global `C^1` solution existence for quadratic costs and non-consensus witness on `S_4`:
    `exists_isAlg1Sol_quadratic`, `alg1_star4_repaired_witness`.
  - Extensions from Section IV-A remarks:
    - Dynamically changing (switching) topologies (Remark 4, L860–861):
      `theorem_PT_Algorithm_switching_repaired`, `theorem_PT_Algorithm_switching_complete_bound`.
    - Free-will arbitrary-time convergence (Remark 5, eq. (23), L863–874; `## Formalization Notes`
      §3): `oneSubExpNeg`, `freeWillChi`, `freeWillCoupling`, `freeWillSlidingGain`,
      `freeWillConsensusGain`, `IsFreeWillSol`, `IsFreeWillUnclippedSol`,
      `counterexample_FreeWill_Algorithm`, `unclipped_freeWill_no_sol_at_switch`,
      `freeWill_sliding_eq_zero`, `freeWill_zero_gradient_sum`,
      `theorem_FreeWill_Algorithm_repaired`, `freeWill_repaired_witness`.
    - Sliding-mode disturbance rejection (Remark 6, eqs. (24a)–(24b), L876–888):
      `theorem_PT_Algorithm_disturbance_repaired`.
    - Time-base-generator approximate optimization (Remark 7, L890–902):
      `theorem_PT_Algorithm_timeBaseGen_gronwall`, `theorem_PT_Algorithm_timeBaseGen_approx`.
    - Joint non-vacuity witnesses: `timeBaseGen_alg1_witness`,
      `disturbed_and_switching_alg1_witness`.
- **Time-Varying Predefined-Time Distributed Optimization (Section IV-B)**:
  - Counterexample to the unscaled `\ell_\infty`-drift gain threshold in Theorem 2 (`## Formalization Notes` §2):
    `counterexample_theorem_PT_Algorithm_time_varying`.
  - Time-varying cost calculus, optimizer Lipschitz continuity, and classical-to-Filippov bridge:
    `timeVaryingGrad_sub_eq`, `continuousOn_hessian_timeVarying`,
    `existsUnique_timeVaryingMinimizer`, `continuousOn_globalOptTimeVarying`,
    `IsAlg2ClassicalSol.toFilippov`.
  - Sliding-manifold reaching and zero-gradient-sum invariance (Step 1):
    `alg2_sliding_eq_zero`, `alg2_zero_gradient_sum`.
  - Amended Theorem 2 for Filippov and classical solutions under `\ell_\infty` and `\ell_2` drift
    bounds: `theorem_PT_Algorithm_time_varying_filippov_repaired`,
    `theorem_PT_Algorithm_time_varying_classical_repaired`,
    `theorem_PT_Algorithm_time_varying_paper_scaled_gain`,
    `theorem_PT_Algorithm_time_varying_l2_repaired`.
  - Concrete four-robot target encirclement Filippov witness on the four-node path `P_4`
    (`path4Matrix`, matching `figures/graph_B.png`): `undirectedEdgeCount_path4Matrix`,
    `algebraicConnectivity_path4Matrix`, `encirclement_predefinedTime_witness`.

### Notes on Non-Theorem Material

- The MATLAB/Simulink numerical simulation plots in Section V (L1090–1232) are empirical
  experiments rather than proved theorems; for Section V-B, `TargetEncirclement.lean` faithfully
  instantiates the four-node path graph `P_4` (`path4Matrix`, matching `figures/graph_B.png`,
  `E = 3`, `\lambda_2 = 2 - \sqrt{2}`) together with the four-robot encirclement cost functions,
  target trajectory, biases, formation offsets, initial positions, and parameters (`\eta = 1/2`,
  `p = 3/10`, `T_m = 2`, `c = 3`, `\mu = 44`) to construct an explicit global Filippov solution
  witness for Theorem 2.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2412_16163.lean` | Root umbrella exporting all modules of the paper |
| `Papers/arxiv_2412_16163/Defs.lean` | Nonsmooth operators, graph/cost assumptions, Algorithms 1–2, and `kappaFactor` |
| `Papers/arxiv_2412_16163/PrelimLemmas.lean` | Lemmas 1–3, AC decay, `\kappa(E, p)` power-series bounds, Hessian and graph estimates |
| `Papers/arxiv_2412_16163/CounterexampleThm1.lean` | Counterexamples to the Jensen step and unscaled Theorem 1 threshold (`S_4`) |
| `Papers/arxiv_2412_16163/CounterexampleThm2.lean` | Counterexample to the unscaled Theorem 2 `\ell_\infty`-drift gain threshold (`K_2`, `n = 25`) |
| `Papers/arxiv_2412_16163/TimeInvariant.lean` | Algorithm 1 Step 1, amended Theorem 1 and corollaries, quadratic existence, `S_4` witness |
| `Papers/arxiv_2412_16163/TimeInvariantExtensions.lean` | Switching-topology extension and shared Bregman Lyapunov / sliding helpers |
| `Papers/arxiv_2412_16163/TimeInvariantRobustness.lean` | Disturbance rejection, time-base-generator approximate optimization, and witnesses |
| `Papers/arxiv_2412_16163/FreeWillArbitraryTime.lean` | Remark 5 free-will algorithm, `\eta \ge 1/2` counterexample, unclipped singularity, repaired `0 < \eta < 1/2` theorem, witness |
| `Papers/arxiv_2412_16163/TimeVarying.lean` | Time-varying calculus, Filippov/classical bridge, Step 1, and amended Theorem 2 variants |
| `Papers/arxiv_2412_16163/TargetEncirclement.lean` | Four-robot target encirclement formation Filippov witness (`P_4` from `graph_B.png`, `T_m = 2`) |
