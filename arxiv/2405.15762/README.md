# Sliding-Mode Nash Equilibrium Seeking for a Quadratic Duopoly Game (`arXiv:2405.15762`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Sliding-Mode Nash Equilibrium Seeking for a Quadratic Duopoly Game* by
Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira, Miroslav Krstić, and Tamer Başar
(`arXiv:2405.15762`), compiled from `VSS_2024_SMC-NES_v10.tex`.
All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Sliding-Mode Nash Equilibrium Seeking for a Quadratic Duopoly Game*
- **Author(s)**: Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira, Miroslav Krstić, Tamer Başar
- **Copyright**: Copyright © 2024 Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira, Miroslav Krstić, Tamer Başar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15762 (`arXiv:2405.15762v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

The formalization covers all mathematical definitions, assumptions, algebraic/trigonometric
expansions, averaging identities, stability analysis, and Section IV duopoly parameters in
`VSS_2024_SMC-NES_v10.tex` (the archive also contains an unrelated orphan `main.tex` file which
is not part of `arXiv:2405.15762`). Numerical simulation plots in Section IV are outside the
scope of theorem proving, while the exact equilibrium and parameter values from Section IV are
formally verified.

- **Nash Equilibrium Characterization (`NashEquilibrium.lean`)**: Connects the quadratic duopoly
  payoffs $J_1, J_2$ to `GameTheory.IsNashEquilibrium`, proves the first-order necessary and
  sufficient optimality condition $H\theta^* + h = 0$ under strict self-concavity ($H_{11}^1 < 0$,
  $H_{22}^2 < 0$), derives existence and uniqueness of $\theta^* = -H^{-1}h$ under Assumption 1
  via the Levy–Desplanques strict row diagonal-dominance theorem
  (`Matrix.IsStrictlyRowDiagDominant.isUnit`), and verifies the Section IV duopoly market
  equilibrium $\theta^* = (130/3, 110/3)$ and payoffs $(8000/9, 2000/9)$.
- **Demodulation & Period Averaging (`DemodulationAveraging.lean`)**: Establishes the exact
  trigonometric expansion of $\hat{G}_i(t) = M_i(t) J_i(\theta^* + \tilde{\theta} + S(t))$,
  existence of a common period $T > 0$ for distinct positive rational frequency multipliers,
  exact shifted-period averages $\frac{1}{T}\int_a^{a+T}\mathcal{H}(t)\,dt = H$,
  $\frac{1}{T}\int_a^{a+T}\delta(t)\,dt = 0$, zero-mean derivative averages, and the exact
  one-period average $\frac{1}{T}\int_a^{a+T}\hat{G}(t,\theta^*+\tilde{\theta})\,dt = H\tilde{\theta}$.
- **Average Sliding-Mode Stability (`AverageStability.lean`)**: Proves Theorem 1 Part I for the
  Filippov differential inclusion $\dot{\hat{G}}^{\mathrm{av}} \in \frac{1}{\omega} H K \mathrm{Sgn}(\hat{G}^{\mathrm{av}})$
  on `EuclideanSpace ℝ (Fin 2)` using `ODE.IsAutFilippovSol` and `ODE.euclideanSetValuedSgn`:
  global existence of Filippov solutions, Lyapunov stability at the origin, exact finite-time
  settling bound $t_s \le \|\hat{G}^{\mathrm{av}}(0)\| / \alpha_0$ (with $t_s > 0$ when
  $\hat{G}^{\mathrm{av}}(0) \neq 0$), and the parameter-error bound
  $\|\tilde{\theta}^{\mathrm{av}}(t)\| \le M_\theta\|\tilde{\theta}^{\mathrm{av}}(0)\| - m t$
  on $[0, t_s)$ and $0$ on $[t_s, \infty)$, with $M_\theta = \|H^{-1}\|\|H\|$ and
  $m = \|H^{-1}\|\alpha_0$.
- **Non-Average Analysis (`NonAverageAnalysis.lean`)**: Proves the exact triangle-inequality
  propagation of Theorem 1 Part II from any $O(1/\omega)$ averaging-proximity bound
  (`theorem1_nonaverage_of_averaging_bound`), and proves counterexamples showing that the
  unfiltered relay loop $u_i = K_i \mathrm{sgn}(M_i y_i)$ does not satisfy the $O(a + 1/\omega)$
  bound both when $J_i(\theta^*) \neq 0$ (`counterexample_violates_theorem1_bound`) and in
  coupled games with $c_1 = c_2 = 0$, $H_{22}^1 = H_{11}^2 = 0$, and
  $J_1(\theta^*) = J_2(\theta^*) = 0$ (`not_theorem1_unfiltered_bound`).
- **Moving-Average Sliding-Mode Repair (`MovingAverageExistence.lean`, `MovingAverageRepair.lean`)**:
  Proves global Filippov solution existence from every initial error $\tilde{\theta}_0$
  (`exists_isMovingAvgSol`) via Euler polygons, Arzelà–Ascoli compactness, and Marchaud convex
  averaging, establishes unconditional finite-time convergence of the one-period moving-average
  sliding-mode control law to an $O(a + 1/\omega)$ neighborhood of $\theta^*$ with explicit
  constants $M_\theta = \|H^{-1}\|\|H\|$, $m = \|H^{-1}\|(\alpha_0/2)$, and
  $t_s = 2\|H\tilde{\theta}_0\|/\alpha_0$ (`movingAverage_nonaverage_finiteTime_bound`), and
  instantiates it on the Section IV duopoly benchmark with $\tilde{\theta}_0 \neq 0$ and $t_s > 0$
  (`duopolyBenchmark_movingAverage_witness`). See [Formalization Notes](#formalization-notes) for details.

## Module Map

- [`Papers/arxiv_2405_15762/Defs.lean`](Papers/arxiv_2405_15762/Defs.lean): game parameters, payoffs, Hessian,
  Assumption 1, probing/demodulation signals, exact expansion components, and Filippov vector fields.
- [`Papers/arxiv_2405_15762/NashEquilibrium.lean`](Papers/arxiv_2405_15762/NashEquilibrium.lean): Nash equilibrium
  characterization, Assumption 1 invertibility, and Section IV duopoly benchmark.
- [`Papers/arxiv_2405_15762/DemodulationAveraging.lean`](Papers/arxiv_2405_15762/DemodulationAveraging.lean): exact
  demodulation expansion, period averages, and formalization notes on printed expansion and
  time-scaling formulas.
- [`Papers/arxiv_2405_15762/AverageStability.lean`](Papers/arxiv_2405_15762/AverageStability.lean): finite-time
  Lyapunov comparison, Filippov solution existence, and Theorem 1 Part I.
- [`Papers/arxiv_2405_15762/NonAverageAnalysis.lean`](Papers/arxiv_2405_15762/NonAverageAnalysis.lean): Theorem 1 Part II
  averaging-proximity bridge and unfiltered-relay counterexamples.
- [`Papers/arxiv_2405_15762/MovingAverageExistence.lean`](Papers/arxiv_2405_15762/MovingAverageExistence.lean): one-period
  moving-average Filippov inclusion and global solution existence (`exists_isMovingAvgSol`).
- [`Papers/arxiv_2405_15762/MovingAverageRepair.lean`](Papers/arxiv_2405_15762/MovingAverageRepair.lean): unconditional
  finite-time convergence (`movingAverage_nonaverage_finiteTime_bound`) and Section IV benchmark
  witness (`duopolyBenchmark_movingAverage_witness`).
- [Formalization Notes](#formalization-notes): statement discrepancies, counterexamples,
  and sharp repairs.

## Formalization Notes

The following mathematical discrepancies were identified in the compiled source
`VSS_2024_SMC-NES_v10.tex` (`arXiv:2405.15762`), together with
formalized counterexamples and repaired statements in `Papers/arxiv_2405_15762/`.

### 1. Printed Trigonometric Expansions of $\mathcal{H}_{ij}(t)$ and $\delta_i(t)$ (Section II-A, `VSS_2024_SMC-NES_v10.tex:279`)

- **Location**: `VSS_2024_SMC-NES_v10.tex`, Section II-A, equations following Eqs. (30)–(31) (`VSS_2024_SMC-NES_v10.tex:264`, lines 279–337).
- **Discrepancy**: Expanding $\hat{G}_i(t) = \frac{2}{a_i}\sin(\omega_i t) J_i(\theta^* + \tilde{\theta} + S(t))$ uses the product-to-sum identity $2\sin(\omega_1 t)\sin(\omega_2 t) = \cos((\omega_1 - \omega_2)t) - \cos((\omega_1 + \omega_2)t)$ (with a minus sign before $\cos((\omega_1 + \omega_2)t)$), as well as $\sin^3(\omega_1 t) = \frac{3}{4}\sin(\omega_1 t) - \frac{1}{4}\sin(3\omega_1 t)$ and $\sin(\omega_1 t)\sin^2(\omega_2 t) = \frac{1}{2}\sin(\omega_1 t) - \frac{1}{4}\sin((\omega_1 - 2\omega_2)t) - \frac{1}{4}\sin((\omega_1 + 2\omega_2)t)$. The printed expressions contain sign and index transcription errors:
  - In $\mathcal{H}_{11}(t)$, $\mathcal{H}_{12}(t)$, and $\mathcal{H}_{22}(t)$, the $\cos((\omega_1 + \omega_2)t)$ terms carry a `+` sign rather than `-`.
  - In $\mathcal{H}_{21}(t)$, coefficients $H_{21}^2, H_{22}^2$ are transposed relative to $H_{11}^2, H_{21}^2$, alongside the same `+` sign on $\cos((\omega_2 + \omega_1)t)$.
  - In $\delta_1(t)$ and $\delta_2(t)$, several sine harmonics are printed as cosine harmonics (e.g., $-\frac{H_{12}^1 a_2}{2}\cos((2\omega_1 - \omega_2)t)$ and $-\frac{H_{22}^1 a_2^2}{2a_1}\cos((\omega_1 - 2\omega_2)t)$ instead of sine terms), and $\delta_2(t)$ contains mismatched player indices. In particular, when $\omega_2 = 2\omega_1$ and $H_{12}^1 \neq 0$ (even with $H_{22}^1 = H_{11}^2 = 0$, strict self-concavity, and Assumption 1), the printed $\delta_1(t)$ has a nonzero period average, violating the zero-mean claim on line 425.
- **Formalized counterexamples**: `DemodulationAveraging.exists_scriptH11Printed_ne_exact` and `DemodulationAveraging.exists_delta1Printed_nonzero_mean` (both verified under all standing assumptions of the paper).
- **Sharp repair**: `Defs.scriptH`, `Defs.delta1`, `Defs.delta2`, and `DemodulationAveraging.pseudoGradEst_zero_expansion`, `pseudoGradEst_one_expansion` give the exact expansion identities; `DemodulationAveraging.average_scriptH_eq_hessian` and `average_deltaVec_eq_zero` prove that the corrected $\mathcal{H}(t)$ has period average $H$ and the corrected $\delta(t)$ has period average $0$ for all distinct positive commensurate frequencies $\omega_1 \neq \omega_2$ (including $\omega_2 = 2\omega_1$).

### 2. Time-Scaling Derivative Factor in the Augmented $\bar{t}$-Dynamics (Section II-D, `VSS_2024_SMC-NES_v10.tex:440`)

- **Location**: `VSS_2024_SMC-NES_v10.tex`, Section II-D, Eq. (61) (`VSS_2024_SMC-NES_v10.tex:440`), and Section II-E, Eq. (66) (`VSS_2024_SMC-NES_v10.tex:461`).
- **Discrepancy**: With $\omega_i = \omega_i' \omega$ and $\bar{t} = \omega t$, the oscillatory functions satisfy $\mathcal{H}(t) = \mathcal{H}_{\mathrm{sc}}(\omega t)$ and $\delta(t) = \delta_{\mathrm{sc}}(\omega t)$ where $\mathcal{H}_{\mathrm{sc}}, \delta_{\mathrm{sc}}$ are independent of $\omega$ and $2\pi$-periodic in $\bar{t}$. By the chain rule,
  $$\frac{d}{d\bar{t}}\hat{G}(\bar{t}/\omega) = \frac{1}{\omega}\mathcal{H}_{\mathrm{sc}}(\bar{t}) K \operatorname{sgn}(\hat{G}(\bar{t}/\omega)) + \frac{d\mathcal{H}_{\mathrm{sc}}}{d\bar{t}}(\bar{t})\tilde{\theta}(\bar{t}/\omega) + \frac{d\delta_{\mathrm{sc}}}{d\bar{t}}(\bar{t}).$$
  The last two terms do not carry the factor $1/\omega$ written in Eq. (61), because $\frac{d}{dt}\mathcal{H}(t) = \omega \frac{d}{d\bar{t}}\mathcal{H}_{\mathrm{sc}}(\bar{t})$ cancels the $1/\omega$ from $\frac{dt}{d\bar{t}} = 1/\omega$. Consequently, the augmented $(\hat{G}, \tilde{\theta})$-system in $\bar{t}$-time is not in the standard slow-time averaging form $\frac{dX}{d\bar{t}} = \frac{1}{\omega}\mathcal{F}(\bar{t}, X, 1/\omega)$. (In addition, the period in $\bar{t}$-time is $2\pi$, while $T = 2\pi/\omega$ is the period in original time $t$.)
- **Formalized statement**: `DemodulationAveraging.deriv_comp_div_omega` and `DemodulationAveraging.timeScaled_chain_rule_discrepancy`.

### 3. Non-Average Convergence Bound for the Unfiltered Relay System (Section III, Theorem 1, `VSS_2024_SMC-NES_v10.tex:491`)

- **Location**: `VSS_2024_SMC-NES_v10.tex`, Section III, Theorem 1 (`VSS_2024_SMC-NES_v10.tex:491`, Eq. (73) at lines 494–498, and proof lines 570–591).
- **Discrepancy**:
  1. **Zero initial-condition edge case**: In the average-system settling-time interval $t_s \in (0, \|\hat{G}^{\mathrm{av}}(0)\| / \alpha_0]$, if $\hat{G}^{\mathrm{av}}(0) = 0$ the half-open interval $(0, 0]$ is empty; the sharp interval is $[0, \|\hat{G}^{\mathrm{av}}(0)\| / \alpha_0]$ in general, and $(0, \|\hat{G}^{\mathrm{av}}(0)\| / \alpha_0]$ whenever $\hat{G}^{\mathrm{av}}(0) \neq 0$ (`AverageStability.avg_finiteTime_sliding_orig`, `AverageStability.trajSettlingTime_pos_of_ne_zero`).
  2. **Unfiltered non-average system (Theorem 1 Part II, Eq. (73))**: The unconditional non-average finite-time convergence bound for the unfiltered sliding-mode relay loop $u_i = K_i \operatorname{sgn}(\hat{G}_i)$ is false under the standing hypotheses of the paper. Because the signum nonlinearity is applied directly to the unfiltered demodulated signal $\hat{G}_i(t) = \frac{2}{a_i}\sin(\omega_i t) J_i(\theta(t))$ without averaging or washout filtering, whenever $J_i(\theta)$ maintains a constant nonzero sign on a neighborhood of the initial estimate $\hat{\theta}(0)$ (for instance, whenever $J_i(\theta^*) > 0$ and $a_i$ is small, or in coupled games with $c_1 = c_2 = 0$ and $J_i(\theta^*) = 0$ started away from $\theta^*$), the sign of $\hat{G}_i(t)$ coincides almost everywhere with $\pm\operatorname{sgn}(\sin(\omega_i t))$ independently of $\tilde{\theta}(t)$. The exact solution of $\dot{\tilde{\theta}}_i = K_i \operatorname{sgn}(\hat{G}_i(t))$ is then a $T$-periodic triangle wave, which remains within $O(1/\omega)$ of $\tilde{\theta}(0)$ for all $t \ge 0$ rather than converging to an $O(a + 1/\omega)$ neighborhood of $\theta^*$.
- **Formalized counterexamples**:
  - `NonAverageAnalysis.counterexampleGame`, `NonAverageAnalysis.counterexampleThetaTilde_solves_exact_and_lin`, and `Papers.arxiv_2405_15762.counterexample_violates_theorem1_bound` (`NonAverageAnalysis.counterexample_violates_theorem1_bound`): strictly concave quadratic duopoly game satisfying Assumption 1 with $\alpha_0 = 1$, arbitrary small $a \in (0, 1/4]$ and large $\omega \ge 10$, solving both the exact and linearized unfiltered relay systems while violating $\|\theta(t) - \theta^*\| \le C(a + 1/\omega)$ for every $C > 0$ and all $t \ge 0$.
  - `NonAverageAnalysis.counterexampleGameZero`, `NonAverageAnalysis.counterexampleThetaTildeZero_solves_exact`, and `Papers.arxiv_2405_15762.not_theorem1_unfiltered_bound` (`NonAverageAnalysis.not_theorem1_unfiltered_bound`): coupled strictly concave game with $c_1 = c_2 = 0$, $H_{22}^1 = H_{11}^2 = 0$, nonzero off-diagonal couplings $H_{12}^1 = H_{21}^2 = 1$, and $J_1(\theta^*) = J_2(\theta^*) = 0$, refuting the unfiltered relay bound of Theorem 1 Part II.
- **Sharp repairs**:
  - **Conditional averaging-proximity bridge**: `NonAverageAnalysis.theorem1_nonaverage_of_averaging_bound` proves the exact piecewise bound Eq. (73) with $M_\theta = \|H^{-1}\|\|H\|$ and $m = \|H^{-1}\|\alpha_0$ for any trajectory $\tilde{\theta}$ satisfying the $O(1/\omega)$ averaging proximity bound (line 572).
  - **Unconditional non-average repair via moving-average filtering**: `MovingAverageExistence.exists_isMovingAvgSol` establishes global Filippov solution existence from every initial error $\tilde{\theta}_0$, `MovingAverageRepair.movingAverage_nonaverage_finiteTime_bound` proves that replacing the unfiltered relay argument $\hat{G}(t)$ by its one-period moving average $\bar{G}(t) = \frac{1}{T}\int_{t-T}^t \hat{G}(s)\,ds$ yields unconditional finite-time convergence to an $O(a + 1/\omega)$ neighborhood of $\theta^*$ with explicit constants $M_\theta = \|H^{-1}\|\|H\|$, $m = \|H^{-1}\|(\alpha_0/2)$, and $t_s = 2\|H\tilde{\theta}_0\|/\alpha_0$ for any fixed $a_1, a_2 > 0$ and all sufficiently large $\omega \ge \omega_0 > 0$ under Assumption 1, and `MovingAverageRepair.duopolyBenchmark_movingAverage_witness` instantiates this on the Section IV duopoly benchmark with $\tilde{\theta}_0 \neq 0$ and $t_s > 0$.
