# Non-Convex Optimization in Federated Learning via Variance Reduction and Adaptive Learning (`arXiv:2412.11660`)

Lean 4 formalization of the federated non-convex optimization convergence analysis from Dipanwita Thakur, Antonella Guzzo, Giancarlo Fortino, and Sajal K. Das, *Non-Convex Optimization in Federated Learning via Variance Reduction and Adaptive Learning* (`arXiv:2412.11660`), verified unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Non-Convex Optimization in Federated Learning via Variance Reduction and Adaptive Learning*
- **Author(s)**: Dipanwita Thakur, Antonella Guzzo, Giancarlo Fortino, Sajal K. Das
- **Copyright**: Copyright © 2024 Dipanwita Thakur, Antonella Guzzo, Giancarlo Fortino, Sajal K. Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11660 (`arXiv:2412.11660`); arXiv:2412.11660
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The formalization develops the full stochastic non-convex convergence and complexity theory for momentum-based variance-reduced federated learning (`fedMVR`) over an arbitrary real Hilbert space `V` (`[NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]`) and arbitrary measurable sample space `Ξ`, reusing upstream `Mathlib` and `CslibFrontier` foundations:

- `CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv.image_le_of_lipschitzWith_hasFDerivAt` for the $L$-smoothness quadratic descent inequality (`descent_lemma_of_isLSmooth`).
- `CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate.integral_apply_eval_eq_integral_integral` and `measurePreserving_update` for product-measure Fubini decoupling across independent mini-batch and iteration draws.

### Modeling & Notation Conventions

- **Algorithm recurrence (`main.tex:404-463` vs. `1278-1363`)**: Following the Appendix convergence analysis (`main.tex:1278-1363`), `fedMVR` formalizes full-participation two-sided momentum variance reduction with initial batch size $\mathcal{B} = bE$, local mini-batch size $b$, and synchronization batch size $bE$ at steps $(t + 1) \equiv 0 \pmod E$ (preserving $\mathrm{clientGradEvals}(T,b,E) \le bE + 4bT = \mathcal{O}(bT)$ and $\mathrm{commRounds}(T,E) \le 1 + \lfloor T/E \rfloor$), harmonizing minor pseudocode typos in Algorithms 1–2 (such as the denominator typo in Algorithm 1 and the $t = 0$ initialization branch in Algorithm 2).
- **Stationarity notions (`main.tex:339` vs. `290, 310, 347, 1355`) and Lemma 1 notation (`main.tex:1310, 1326`)**: Both squared-norm stationarity $\mathbb{E}\|\nabla f(\omega)\|^2 \le \varepsilon$ (`theorem2_convergence_and_complexity`) and Definition I's unsquared norm $\mathbb{E}\|\nabla f(\omega)\| \le \varepsilon$ (`theorem2_unsquared_stationarity`, via Jensen's inequality) are formalized. In `lemma1_condExp`, the gradient symbol $\nabla$ on $f^{(n)}(\omega_t^n)$ (`main.tex:1310`, restored in `main.tex:1326`) and the iterate indices (`main.tex:1326`, stated accurately in `main.tex:1310`) follow the consistent form.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2412_11660.lean` | Public entrypoint re-exporting all submodules. |
| `Papers/arxiv_2412_11660/Defs.lean` | Objectives, Assumptions 1–5, mean-squared sample smoothness, Definition I, STORM update, product probability space, `fedMVR`, complexity counters, `FedProblem`, and core algebraic/Hilbert-space identities. |
| `Papers/arxiv_2412_11660/Parameters.lean` | Adaptive step-size and momentum schedule (`paramK`, `paramC`, `paramW`, `stepSize`, `prevStepSize`, `momentumWeight`), cube-root potential cancellation bounds, and `v ∈ [0, 1]` tradeoff/scaling identities. |
| `Papers/arxiv_2412_11660/Lemma1.lean` | **Lemma 1** in abstract filtration/`condExp` form (`lemma1_condExp`), product-measure variance decoupling (`integral_norm_sum_sq_pi`), and `fedMVR` measurability/norm bounds. |
| `Papers/arxiv_2412_11660/Variance.lean` | Trajectory orthogonality (`fedMVR_gradError_sq_succ`), initial error bound (`fedMVR_init_gradError_sq_le`), and local/synchronization innovation variance bounds. |
| `Papers/arxiv_2412_11660/Consensus.lean` | Within-epoch iterate consensus error bounds (`sum_iterConsensusErr_le`, `sum_sync_iterConsensusErr_le`) and momentum consensus error bound (`sum_momConsensusErr_le`). |
| `Papers/arxiv_2412_11660/Convergence.lean` | Master finite-time convergence inequality (`theorem_convergence_master_bound`), **Theorem 1** (`theorem1_convergence_rate`), **Theorem 2 (i)–(iii)** (`theorem2_convergence_and_complexity`), and the Definition I norm corollary (`theorem2_unsquared_stationarity`). |
| `Papers/arxiv_2412_11660/Witnesses.lean` | Non-degenerate non-convex multi-client witness (`nonvacuity_fedProblem_nonconvex`) and compiling counterexamples supporting `## Formalization Notes`. |

## Formalized Results

All declarations live in `namespace Papers.arxiv_2412_11660`.

| Paper Reference (`main.tex`) | Lean Declaration | Summary |
| --- | --- | --- |
| Problem Eq. (1) (`main.tex:300-306`) & Eq. `eq:p1` (`main.tex:431-434`) | `globalObjective`, `weightedObjective`, `globalGrad`, `hasGradientAt_globalObjective` | Uniform and weighted federated objectives and exact gradient formula. |
| Assumption 1 (`main.tex:314-316`) | `IsLSmooth`, `descent_lemma_of_isLSmooth`, `isLSmooth_globalObjective`, `IsMeanSquaredSmooth`, `grad_lip_of_isMeanSquaredSmooth` | $L$-smoothness of client and global objectives, descent lemma, and sample-level mean-squared smoothness. |
| Assumption 2 (`main.tex:319-325`) | `HasBoundedLocalVariance`, `HasBoundedHeterogeneity` | Local stochastic variance $\sigma^2$ and global gradient heterogeneity $\zeta^2$ (written $\nabla^2$ in `main.tex`). |
| Assumption 3 (`main.tex:327-329`) | `HasBoundedStochasticGrad` | Uniform stochastic gradient norm bound $G$. |
| Assumption 4 (`main.tex:331-334`) | `HasUnbiasedStochasticGrad` | Unbiasedness $\mathbb{E}_\xi[g_i(x, \xi)] = \nabla F_i(x)$. |
| Assumption 5 (`main.tex:336-338`) | `IsNonnegObjective`, `globalObjective_nonneg` | Nonnegativity of local and global objectives ($f^* \ge 0$). |
| Definition I (`main.tex:339`) & squared expectation form (`main.tex:290, 310, 347`) | `IsEpsStationary`, `IsSqEpsStationary`, `integral_norm_le_of_isSqEpsStationary` | Norm and squared-norm $\varepsilon$-stationarity definitions and Jensen bridge. |
| STORM direction Eq. `eq:vr` (`main.tex:393-399`) & Algorithms 1–2 (`main.tex:404-463`) | `stormDirection`, `stormDirection_eq_convex_comb`, `fedMVRInit`, `fedMVRStep`, `fedMVR`, `clientGradEvals`, `commRounds`, `clientGradEvals_le`, `commRounds_le` | Two-sided momentum variance-reduced federated trajectory and exact sample/communication counters. |
| Adaptive schedule & tradeoff (`main.tex:1278-1300, 1335-1341`) | `paramK`, `paramC`, `paramW`, `stepSize`, `momentumWeight`, `paramC_eq`, `tradeoff_endpoints`, `complexity_scaling_identities` | Adaptive step-size/momentum schedule, exact identity for $c$, and $v \in [0, 1]$ tradeoff endpoints. |
| **Lemma 1** (`main.tex:1307-1330`) | `lemma1_condExp`, `fedMVR_gradError_sq_succ` | Filtration conditional-expectation orthogonality on a real Hilbert space and concrete trajectory error recursion. |
| **Master Inequality** (`main.tex:1351`) | `theorem_convergence_master_bound` | Exact finite-time bound on $\frac{1}{T}\sum_{t<T}\mathbb{E}\|\nabla f(\bar{\omega}_t)\|^2$ with constants $32, 2, 8, \frac{1}{2}, 256^2, 64^2$. |
| **Theorem 1** (`main.tex:1278-1295`) | `theorem1_convergence_rate` | Tradeoff rate $\mathcal{O}((f(\omega_0)-f^*)/(N^{2v/3}T^{1-v/3})) + \tilde{\mathcal{O}}((\sigma^2+\zeta^2)/(N^{2v/3}T^{1-v/3}))$. |
| **Theorem 2 (i)–(iii)** (`main.tex:1332-1363`) | `theorem2_convergence_and_complexity`, `theorem2_unsquared_stationarity` | Constructive $(T, E, b)$ achieving $\mathbb{E}\|\nabla f(\bar{\omega}_t)\|^2 \le \varepsilon$ with $\tilde{\mathcal{O}}(N^{-1}\varepsilon^{-3/2})$ per-client sample, $\tilde{\mathcal{O}}(\varepsilon^{-3/2})$ total sample, and $\tilde{\mathcal{O}}(\varepsilon^{-1})$ communication complexity (plus Definition I unsquared $\tilde{\mathcal{O}}(\varepsilon^{-3}) / \tilde{\mathcal{O}}(\varepsilon^{-2})$ corollary). |
| Non-vacuity witness | `witnessFedProblem`, `nonvacuity_fedProblem_nonconvex` | Explicit non-convex, heterogeneous, noisy two-client `FedProblem` on $\mathbb{R}^2$ instantiating `theorem_convergence_master_bound`. |

## Formalization Notes

During formalization of `arXiv:2412.11660`, several discrepancies in the source preprint were identified, verified with compiling witnesses in `Papers/arxiv_2412_11660/Witnesses.lean`, and resolved cleanly in the formal statements:

1. **Step-size denominator constant $w$ (`main.tex:1280, 1338`)**:
   The preprint prints $w = \max\{(4LkE)^3 - \sigma^2 t,\, 2\sigma^2,\, (ck/(16LE))^3\}$, which contains a stray iteration index $t$ inside the constant $w$ and a factor of $4LkE$ instead of $16LkE$. Under this literal formula (`paramWLiteral` / `stepSizeLiteral`), at $L = \sigma = b = N = E = t = 1$, we have $c\eta_1^2 > 1$ (proved in `Papers.arxiv_2412_11660.counterexample_literal_paramW_beta_gt_one`), violating the momentum weight bound $\beta_t \in [0, 1]$. Replacing $4LkE$ by $16LkE$ and removing the stray $t$ yields `paramW` $= \max\{(16LkE)^3 - \sigma^2,\, 2\sigma^2,\, (ck/(16LE))^3\}$, which simultaneously ensures $\eta_t \le 1/(16LE)$, $\beta_{t+1} = c\eta_t^2 \in (0, 1]$ for all $t \ge 0$, and the exact constants $32LE/T$ and $8E/T$ printed in `main.tex:1351`.

2. **Logarithmic factor in Theorem 2 (ii)–(iii) (`main.tex:1344-1345, 1354-1361`)**:
   While Theorem 1's prose (`main.tex:1296`) and Theorem 2 (i) (`main.tex:1343, 1351`) explicitly include the $\log(T + 1)$ factor ($\tilde{\mathcal{O}}$), Theorem 2 (ii)–(iii) omit the tilde and write $\mathcal{O}(\varepsilon^{-3/2})$ and $\mathcal{O}(\varepsilon^{-1})$. As proved in `Papers.arxiv_2412_11660.counterexample_omitted_log_factor`, for any $N > 0$, $v \le 1$ (in particular $v \in [0, 1]$), and constant $C > 0$, choosing $T(\varepsilon) = C N^{-2v/(3-v)} \varepsilon^{-3/(3-v)}$ makes $\log(T(\varepsilon)+1) / (N^{2v/3} T(\varepsilon)^{1 - v/3}) > \varepsilon$ for small $\varepsilon > 0$. `theorem2_convergence_and_complexity` proves the sharp logarithmic complexity bounds $\tilde{\mathcal{O}}(N^{-1}\varepsilon^{-3/2})$, $\tilde{\mathcal{O}}(\varepsilon^{-3/2})$, and $\tilde{\mathcal{O}}(\varepsilon^{-1})$ with an explicit $M = 1 + \log(4A/\varepsilon)$ factor.

3. **Mean-squared sample smoothness beyond literal Assumption 1 (`main.tex:314-316`)**:
   Literal Assumption 1 states $L$-smoothness only for each expected local objective $F_i$, whereas STORM/MVR variance reduction requires controlling $\mathbb{E}_\xi\|g_i(x,\xi) - g_i(y,\xi)\|^2$ across coupled draws. As proved in `Papers.arxiv_2412_11660.counterexample_smoothness_without_sample_smoothness`, literal Assumptions 1–5 do not imply mean-squared sample smoothness for any $L$. The formalization therefore includes `IsMeanSquaredSmooth` in `FedProblem` (which implies $L$-Lipschitzness of $\nabla F_i$, proved in `grad_lip_of_isMeanSquaredSmooth`).
