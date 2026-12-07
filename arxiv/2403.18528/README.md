# Limited Attention Allocation in a Stochastic Linear Quadratic System with Multiplicative Noise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiangyu Cui, Jianjun Gao, and Lingjie Kong, *Limited Attention Allocation in a Stochastic Linear Quadratic System with Multiplicative Noise* (`arXiv:2403.18528`, compiled source `MMV_learning_one_column.tex`).

## Formalization Notes

All items below refer to the compiled LaTeX source `MMV_learning_one_column.tex` (`arXiv:2403.18528`).

### 1. Missing Matrix Square Root in Signal Simulation Formula (Section 3, Algorithm 3.1, Step 3, line 289)

- **Source statement**: In Step 3 of Algorithm 3.1 (`MMV_learning_one_column.tex`, line 289), the simulated signal realization is written as
  $$\bm{s}_{t+}(\bm{\lambda}_t)^{(\ell_1, i)} = (\bm{I} - \bm{\Phi})\bm{f}_t^{(i)} + (\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda}_t))\bm{\varepsilon}_1^{(\ell_1)},$$
  where $\bm{\varepsilon}_1^{(\ell_1)} \sim \mathcal{N}(\bm{0}, \bm{I}_k)$ (line 273).
- **Note**: In Section 2 (lines 89–93 and 137), the signal is $\bm{s}_{t+}(\bm{\lambda}_t) = \bm{f}_{t+1} + \bm{v}_{t+1}(\bm{\lambda}_t)$ with conditional distribution $\bm{s}_{t+}(\bm{\lambda}_t) \mid \mathcal{F}_t \sim \mathcal{N}((\bm{I} - \bm{\Phi})\bm{f}_t, \bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda}_t))$. Multiplying a standard normal vector $\bm{\varepsilon}_1^{(\ell_1)}$ by $(\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda}_t))$ without taking the matrix square root $^{1/2}$ produces covariance $(\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda}_t))^2$ instead of $\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda}_t)$ (unlike lines 287–288 of Step 3, which apply $^{1/2}$ to $\bm{\Sigma}_{\bm{f},t+}(\bm{\lambda}_t)$ and $\bm{\Sigma}_{\bm{\epsilon}}$).
- **Counterexample and formalization**:
  - `AttentionLQProblem.mcPaperLiteralSignalSample` and `AttentionLQProblem.map_mcPaperLiteralSignalSample` (`Papers/arxiv_2403_18528/Algorithm.lean`) prove that the literal formula has covariance $(\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda}_t))^2$, and `erratum1_literal_signal_cov_ne` (`Papers/arxiv_2403_18528/Witnesses.lean`) verifies $(\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda}))^2 \neq \bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda})$ on `witnessMVProblem` at $\bm{\lambda} = (1)$.
  - `AttentionLQProblem.mcSignalSample`, `AttentionLQProblem.mcNormSignalSample`, `AttentionLQProblem.map_signalObsMat_mcSignalSample`, and `AttentionLQProblem.map_mcNormSignalSample` (`Papers/arxiv_2403_18528/Algorithm.lean`) formalize the repaired generator using $(\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda}_t))^{1/2}$ (and its continuous boundary extension $\bm{R}_e(\bm{\lambda}_t)^{1/2}$).

### 2. Uninverted Cumulative Risk-Free Return Factor in Optimal Portfolio Policy (Section 4, Theorem 4.1, line 317)

- **Source statement**: In Theorem 4.1 (`MMV_learning_one_column.tex`, line 317), the optimal portfolio policy is written as
  $$\bm{u}_{t+}^\star(x_t, \Lambda_t, \bm{f}_t, \bm{s}_{t+}(\bm{\lambda}_t^\star)) = - E_{t+}[h_{t+1}(\Lambda_{t+1}, \bm{f}_{t+1})\bm{b}_{t+1}\bm{b}_{t+1}^\prime]^{-1} E_{t+}[h_{t+1}(\Lambda_{t+1}, \bm{f}_{t+1})\bm{b}_{t+1}] a_{t+1}(x_t - \rho_t(d - \mu^\star)),$$
  where $\rho_t = \prod_{s=t}^{T-1} a_{s+1}$ with $a_{s+1} > 1$ (line 301).
- **Note**: On line 306, the auxiliary state is defined by $y_t = x_t - (d - \mu)\rho_t^{-1}$, and lines 332 and 339 evaluate the initial auxiliary state at $y_0 = x_0 - \rho_0^{-1}(d - \mu^\star)$. Applying Theorem 3.1 to $y_t$ substitutes $y_t = x_t - \rho_t^{-1}(d - \mu^\star)$, whereas line 317 prints $\rho_t(d - \mu^\star)$ without the reciprocal $^{-1}$. Whenever $t < T - 1$ and $a_{s+1} > 1$, $\rho_t > 1 \neq \rho_t^{-1}$, so the uninverted policy fails to satisfy the expected terminal wealth constraint $E_0[x_T] = d$.
- **Counterexample and formalization**:
  - `erratum2_literal_ctrl_fails_mean` (`Papers/arxiv_2403_18528/Witnesses.lean`) constructs `erratum2MVProblem` (`n = 2, k = 1, T = 2`, $a_1 = a_2 = 2 > 1$, $\rho_0 = 4, \rho_1 = 2$, $x_0 = 0$, $d = 4$) satisfying all standing assumptions including $k < n$, Assumption 3.1, and $E_{1+}[\bm{b}_2] \neq \bm{0}$, and proves that the literal formula `AttentionLQProblem.mvPaperLiteralCtrl` yields $E_0[x_2] = 32 \neq 4 = d$.
  - `AttentionLQProblem.mvOptCtrl` (`Papers/arxiv_2403_18528/MeanVariance.lean`) together with `GaussianShockSpace.integral_terminal_mvOptPolicy`, `GaussianShockSpace.variance_terminal_mvOptPolicy`, and `GaussianShockSpace.variance_terminal_mvOptPolicy_le` (`Papers/arxiv_2403_18528/EfficientFrontier.lean`) formalize the repaired policy using $\rho_t^{-1}(d - \mu^\star)$ and prove $E_0[x_T^\star] = d$ and global mean-variance optimality on the efficient frontier.

### 3. Misprinted Index in Base-Case Value Bound in Proof of Theorem 4.1 (Section 4, Theorem 4.1 proof, line 335)

- **Source statement**: In the proof of Theorem 4.1 (`MMV_learning_one_column.tex`, lines 334–335), after noting $E_{(T-1)+}[\bm{b}_T \bm{b}_T^\prime]^{-1} \succ 0$ and $E_{(T-1)+}[\bm{b}_T] \neq \bm{0}$, the text states
  $$h_{T-1}(\Lambda_{T-1}, \bm{f}_{T-1}) < a_{T-1}^2.$$
- **Note**: At the final period $t = T - 1$, the state equation is $x_T = a_T x_{T-1} + \bm{b}_T^\prime \bm{u}_{(T-1)+}$ with $q_{T-1} = 0$, $q_T = h_T = 1$, and $\rho_{T-1} = \prod_{s=T-1}^{T-1} a_{s+1} = a_T$. Thus the Schur-complement bound is $h_{T-1}(\Lambda_{T-1}, \bm{f}_{T-1}) < a_T^2 = \rho_{T-1}^2$ (and $a_{T-1}$ does not enter at period $T - 1$; when $T = 1$ there is no $a_0$). Whenever $a_{T-1} < a_T$, $h_{T-1}(\Lambda_{T-1}, \bm{f}_{T-1})$ can exceed $a_{T-1}^2$ while staying strictly below $a_T^2 = \rho_{T-1}^2$.
- **Counterexample and formalization**:
  - `erratum3_h_T_minus_1_ge_a_T_minus_1_sq` (`Papers/arxiv_2403_18528/Witnesses.lean`) constructs `erratum3MVProblem` (`n = 2, k = 1, T = 2`, $a_1 = 2 < 10 = a_2$) satisfying all standing assumptions ($k < n$, Assumption 3.1, $a_{t+1} > 1$, $E_{1+}[\bm{b}_2] \neq \bm{0}$) and proves $h_1(0, \bm{0}) = 50$, so $a_1^2 = 4 < h_1(0, \bm{0}) = 50 < 100 = a_2^2 = \rho_1^2$ and $\neg(h_{T-1}(\Lambda_{T-1}, \bm{f}_{T-1}) < a_{T-1}^2)$.
  - `AttentionLQProblem.dpValueCoeff_lt_cumRiskFreeReturn_sq` and `GaussianShockSpace.dpValueCoeff_zero_lt_of_terminalPostReturnMean_not_ae_zero` (`Papers/arxiv_2403_18528/ValueBounds.lean`) prove the amended inequality $h_t(\Lambda_t, \bm{f}_t) < \rho_t^2$ for all $t < T$ (in particular $h_{T-1}(\Lambda_{T-1}, \bm{f}_{T-1}) < a_T^2 = \rho_{T-1}^2$).

## Source & Attribution

- **Title**: *Limited Attention Allocation in a Stochastic Linear Quadratic System with Multiplicative Noise*
- **Author(s)**: Xiangyu Cui, Jianjun Gao, Lingjie Kong
- **Copyright**: Copyright © 2024 Xiangyu Cui, Jianjun Gao, Lingjie Kong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18528 (`arXiv:2403.18528v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, theorems, witnesses, and counterexamples are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**:
  - **Section 2 (`Basic Setting`)**: the baseline factor-driven multiplicative-noise stochastic LQ problem $(P_C)$, the limited-attention stochastic LQ problem $(P_{AC})$, the attention budget simplex $\Delta_{\mathrm{att}}(\Lambda)$, the normalized and standard Kalman filtering updates for $\bm{f}_{t+1}, \bm{b}_{t+1} \mid \mathcal{F}_t$ and $\bm{f}_{t+1}, \bm{b}_{t+1} \mid \mathcal{F}_{t+}$ (including continuous extension to the zero-attention boundary $\lambda_{j,t} = 0$), Footnote 1 differential entropy reduction $H(f_{j,t+1}) - H(f_{j,t+1} \mid s_{j,t+}(\lambda_{j,t})) = \frac{1}{2}\lambda_{j,t}\theta_j$, pre- and post-attention filtrations $\mathcal{F}_t, \mathcal{F}_{t+}$, and two-stage Gaussian period disintegration.
  - **Section 3 (`Optimal Attention Allocation Policy and Optimal Control Policy`)**: Assumption 3.1 (`HasPosDefPostReturnCov`), Schur-complement quadratic optimality and strict positivity bounds, Borel-measurable lexicographic $\arg\min$ selection over $\Delta_{\mathrm{att}}(\Lambda)$, backward dynamic programming value coefficients $h_t(\Lambda_t, \bm{f}_t)$, the Radon–Nikodym tilted posterior measure $Q_{t+}(\bm{\lambda}_t)$ proof, optimal attention allocation and feedback control policies $(\bm{\lambda}_t^\star, \bm{u}_{t+}^\star)$, global Bellman optimality verification $J_0(x_0, \Lambda_0, \bm{f}_0) = h_0(\Lambda_0, \bm{f}_0)x_0^2$ over both general adapted and Markovian policies (Theorem 3.1), specialization to the zero-attention benchmark $(P_C)$, and Algorithm 3.1 (Monte Carlo sample generators, strong-law consistency as $L \to \infty$, bound-preserving piecewise-multilinear grid interpolation, and backward value-table recursion).
  - **Section 4 (`Application in Dynamic Mean-Variance Portfolio Selection`)**: the dynamic mean-variance portfolio problem $(MV)$, shifted auxiliary LQ problem $(\mathcal{A}_\mu)$, strict upper bounds $h_t(\Lambda_t, \bm{f}_t) < \rho_t^2$ under $E_{(T-1)+}[\bm{b}_T] \neq \bm{0}$, optimal Lagrange multiplier $\mu^\star$, optimal portfolio and attention policies, and exact mean-variance efficient frontier (Theorem 4.1).
  - **Statement discrepancies**: three typographical/index discrepancies in `MMV_learning_one_column.tex` are documented with compiling counterexamples and amended theorems in `## Formalization Notes` and `Papers/arxiv_2403_18528/Witnesses.lean`.
- **Empirical section outside scope**: Empirical backtesting plots and rolling-window dataset summary on Kenneth R. French Fama-French three-factor and five-industry portfolio data (Section 4, lines 345–403, containing no mathematical theorems or proofs) are outside the scope of this formalization.

## Module Map

| Module | Paper Section | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_18528/Model.lean` | Section 2 | Stage cost block matrix $\bm{B}_t$, problem $(P_{AC})$, attention simplex $\Delta_{\mathrm{att}}(\Lambda)$, Kalman filtering operators, boundary continuity at $\bm{\lambda} = 0$, and Footnote 1 differential entropy reduction. |
| `Papers/arxiv_2403_18528/ShockSpace.lean` | Section 2 | Gaussian shock probability space (`GaussianShockSpace`), existence proof, factor and wealth state trajectories, and shock filtration. |
| `Papers/arxiv_2403_18528/Filtering.lean` | Section 2 | Prior and posterior conditional Gaussian laws $\bm{f}_{t+1}, \bm{b}_{t+1}, \tilde{\bm{s}}_{t+}$ and two-stage Gaussian period disintegration. |
| `Papers/arxiv_2403_18528/Filtration.lean` | Section 2 | Pre- and post-attention filtrations $\mathcal{F}_t, \mathcal{F}_{t+}$, raw-signal equivalence, adapted policy class (`AdaptedPolicy`), and adapted period disintegration. |
| `Papers/arxiv_2403_18528/BellmanMoments.lean` | Section 3 | Assumption 3.1 (`HasPosDefPostReturnCov`), Schur complement bounds, Borel-measurable lexicographic $\arg\min$ selector, weighted posterior moments, and strict positive definiteness of the Bellman block matrix. |
| `Papers/arxiv_2403_18528/DynamicProgramming.lean` | Section 3 | Backward dynamic programming value coefficients $h_t(\Lambda_t, \bm{f}_t)$, regularity/bounds, and optimal attention and control policies $(\bm{\lambda}_t^\star, \bm{u}_{t+}^\star)$. |
| `Papers/arxiv_2403_18528/TiltedMeasure.lean` | Section 3 | Equivalent Radon–Nikodym tilted measure $Q_{t+}(\bm{\lambda}_t)$ in Theorem 3.1's proof, mutual absolute continuity $Q_{t+} \sim P_{t+}$, tilted covariance positive definiteness, and block-matrix decomposition. |
| `Papers/arxiv_2403_18528/Optimality.lean` | Sections 2–3 | Theorem 3.1 (`thm:opt`) global Bellman optimality verification $J_0(x_0, \Lambda_0, \bm{f}_0) = h_0(\Lambda_0, \bm{f}_0)x_0^2$ over general adapted and Markovian policies and zero-attention benchmark $(P_C)$. |
| `Papers/arxiv_2403_18528/Algorithm.lean` | Section 3 | Algorithm 3.1 (`algo:1`) Steps 1 and 3 Monte Carlo sample transforms, empirical moment/Bellman averages, and strong-law consistency as $L \to \infty$. |
| `Papers/arxiv_2403_18528/GridInterpolation.lean` | Section 3 | Algorithm 3.1 (`algo:1`) Steps 2, 4, and 5 bound-preserving piecewise-multilinear grid interpolation and backward value-policy table recursion. |
| `Papers/arxiv_2403_18528/MeanVariance.lean` | Section 4 | Problem $(MV)$, auxiliary problem $(\mathcal{A}_\mu)$, optimal multiplier $\mu^\star$, optimal portfolio policy, and dual concavity. |
| `Papers/arxiv_2403_18528/ValueBounds.lean` | Section 4 | Unconditional value bound $h_t(\Lambda_t, \bm{f}_t) \le \rho_t^2$ and strict bound $h_0(\Lambda_0, \bm{f}_0) < \rho_0^2$ under Assumption 3.1 and $E_{(T-1)+}[\bm{b}_T] \neq \bm{0}$. |
| `Papers/arxiv_2403_18528/EfficientFrontier.lean` | Section 4 | Theorem 4.1 (`eq:lambda-2`) shifted trajectory reduction, target mean attainment, efficient frontier variance, and global optimality across adapted and Markovian policies. |
| `Papers/arxiv_2403_18528/Witnesses.lean` | Sections 2–4 | Concrete two-asset, one-factor, two-period non-vacuity witness (`witnessMVProblem`) and compiling counterexamples for the three source discrepancies in `## Formalization Notes`. |
| `Papers/arxiv_2403_18528.lean` | All | Root module exporting all fourteen modules of the formalization. |
