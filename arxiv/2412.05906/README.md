# Reinforcement Learning for a Discrete-Time Linear-Quadratic Control Problem with an Application (`arXiv:2412.05906v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lucky Li, *Reinforcement Learning for a Discrete-Time Linear-Quadratic
Control Problem with an Application* (`arXiv:2412.05906v2`, `LQMVL20250202.tex`).

## Formalization Notes

The notes below record mathematical discrepancies encountered while formalizing the compiled source
`LQMVL20250202.tex` of Lucky Li, *Reinforcement Learning for a Discrete-Time Linear-Quadratic
Control Problem with an Application* (`arXiv:2412.05906v2`). For the mathematical claims below,
the repository includes compiling counterexamples to the printed expressions on genuine
probability/matrix carriers satisfying all standing assumptions of the paper together with proofs
of the amended statements under standard Lean axioms.

---

### 1. Appendix A, Lemma 2 (`\label{lem:P}`, `LQMVL20250202.tex:764–904`)

- **Printed statement**: In Lemma 2 (`LQMVL20250202.tex:784–786` and proof lines `872–874`), the
  state-noise contribution to `F` in `\mathbb{E}[x_{t+1}' P x_{t+1} \mid \mathcal{F}_t]` is written
  as `\mathrm{diag}(C, \bar C)' P \mathrm{diag}(C, \bar C)` for an arbitrary `2 \times 2` matrix
  `P`, and `F`, `H`, `G` are written in terms of raw entries of `P` without symmetrization.
- **Note**: Because `\mathbb{E}[w_t^x w_t^y] = \rho` (`LQMVL20250202.tex:132`), the
  cross-noise expectation `C \bar C P_{12} \mathbb{E}[w_t^x w_t^y]` carries a factor of `\rho`,
  giving `\rho C \bar C P_{12}` rather than `C \bar C P_{12}` whenever `\rho \neq 1` and
  `C \bar C P_{12} \neq 0`. Furthermore, when `P` is not symmetric (`P_{12} \neq P_{21}`),
  representing `\mathbb{E}[x_{t+1}' P x_{t+1} \mid \mathcal{F}_t]` with symmetric state/cross forms
  replaces `P` by `\frac{1}{2}(P + P')`.
- **Counterexample and formalization**: `Papers.arxiv_2412_05906.lemma_P_paper_counterexample` refutes
  the `\rho`-omission on symmetric `P = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}` with
  `\rho = 0, C = \bar C = 1` on `correlatedWhiteNoiseStd`, while
  `Papers.arxiv_2412_05906.condQuadExpectation_eq_repairedRiccati` proves the exact identity for
  arbitrary `2 \times 2` matrices `P` using `\frac{1}{2}(P + P')` and `\rho C \bar C`.

---

### 2. Section 2, Theorem 1 (`\label{thm:general}`, `LQMVL20250202.tex:190–217`)

- **Printed statement**: In Theorem 1 (`LQMVL20250202.tex:208–209`), the off-diagonal entries of
  `F_t` are written as `A \bar A P_{t+1,12} + C \bar C P_{t+1,12}` and
  `A \bar A P_{t+1,21} + C \bar C P_{t+1,21}`.
- **Note**: Inherited from Appendix A Lemma 2, the cross-noise term omits `\rho` and should
  be `(A \bar A + \rho C \bar C) P_{t+1,12}` (noting that Proposition 1 in Section 3 sets `C = 0`,
  where this term vanishes).
- **Counterexample and formalization**: `Papers.arxiv_2412_05906.thm_general_paper_counterexample`
  exhibits a one-step (`T = 1`) system with `C = \bar C = 1`, `\rho = 0`, and symmetric positive
  semidefinite `Q_T = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}` on `correlatedWhiteNoiseStd`
  where `paperGeneralValue` disagrees with the true Bellman optimum `optimalValueFunction`.
  `Papers.arxiv_2412_05906.thm_general_repaired` proves dynamic programming verification for the
  `\rho`-repaired Riccati recursion (`repairedRiccatiMatrix`).

---

### 3. Section 2, Theorem 2 (`\label{thm:Q}`, `LQMVL20250202.tex:228–263`, Appendix C `1191–1426`)

- **Printed statement**: Theorem 2 states closed-form scalar powers for `P_t`, `g_t`
  (`\label{eq:optimal_j}`, `LQMVL20250202.tex:231–237`), and `\pi_t^*`
  (`\label{eq:optimal_policy}`, `LQMVL20250202.tex:239–243`) for `m`-dimensional controls
  `u_t \in \mathbb{R}^m`, writing `A \bar A + C \bar C` in `P_{t,12}`, `P_{t,22}`, `g_t`
  (`LQMVL20250202.tex:250, 252, 259`) and in Appendix C (`1201, 1220–1221, 1253, 1269, 1274–1275,
  1341–1342, 1372–1376, 1391–1395`), and writing `\frac{\lambda}{4} \ln(r_1) (T - t - 1)(T - t)`
  in `\eqref{eq:optimal_j}` (`235`, `1413–1422`), where
  `r_1 = (A^2 + C^2) - (AB + CD)(B'B + D'D)^{-1}(AB + CD)'`.
- **Note**:
  1. As in Theorem 1, `A \bar A + C \bar C` omits `\rho` and should read `A \bar A + \rho C \bar C`.
  2. For control dimension `m \ge 2`, `B, D \in \mathbb{R}^{1 \times m}` are row vectors, so
     `B'B + D'D \in \mathbb{R}^{m \times m}` has rank at most `2`:
     - When `m \ge 3`, or when `m = 2` with `B_0 D_1 - B_1 D_0 = 0`, `B'B + D'D` is singular
       (`|B'B + D'D| = 0`), so `(B'B + D'D)^{-1}` does not exist as a nonsingular inverse.
     - When `m = 2` with `B_0 D_1 - B_1 D_0 \neq 0`, setting
       `M = \begin{pmatrix} B \\ D \end{pmatrix} \in \mathbb{R}^{2 \times 2}` makes `M` invertible
       with `M'M = B'B + D'D` and `[A \; C]M = AB + CD`, so the Schur complement
       `r_1 = (A^2 + C^2) - [A \; C]M(M'M)^{-1}M'[A \; C]'` vanishes identically
       (`P_{T-1,11} = 0`), causing `G_{T-2}` (`255`) and `\ln r_1` (`235`) to degenerate for
       horizons `T \ge 2`.
  3. In lines `234–235` and `1413–1422`, evaluating `\ln |G_k|` on the `m \times m` matrix
     `G_k = (B'B + D'D) r_1^{T-k-1}` drops the `m`-th power on the scalar factor `r_1^{T-k-1}`
     (`\det(r_1^{T-k-1} (B'B + D'D)) = |B'B + D'D| (r_1^{T-k-1})^m`), which yields
     `\frac{m\lambda}{4} \ln(r_1)(T - t - 1)(T - t)` rather than
     `\frac{\lambda}{4} \ln(r_1)(T - t - 1)(T - t)` whenever `m \neq 1`.
- **Counterexample and formalization**: `Papers.arxiv_2412_05906.thm_Q_paper_counterexample` refutes the
  `A \bar A + C \bar C` formula for `m = 1` when `C = \bar C = 1, \rho = 0`;
  `Papers.arxiv_2412_05906.thm_Q_dim_two_degenerate` proves that the two-dimensional Schur
  complement vanishes identically whenever `B_0 D_1 - B_1 D_0 \neq 0`; and
  `Papers.arxiv_2412_05906.thm_Q_repaired` proves the closed-form solution for scalar controls
  (`m = 1`) with `A \bar A + \rho C \bar C`.

---

### 4. Section 4.1, Lemma 1 (`\label{lem:KLN}`, `LQMVL20250202.tex:403–450`)

- **Printed statement**: In Lemma 1 (`LQMVL20250202.tex:426–429` and Appendix E lines
  `1664, 1708–1710`), the recursion for `M_t` under `\pi_t^0(u) = \mathcal{N}(K z_t, \lambda L N^{T-t-1})`
  puts `A \bar A M_{t+1,12} + (2 A B K_2 + (B^2 + D^2) K_1' K_2) M_{t+1,11}` in entry `(1, 2)` and
  `(A \bar A + 2(\bar A B + \rho \bar C D) K_1) M_{t+1,21} + (B^2 + D^2) K_2' K_1 M_{t+1,11}` in
  entry `(2, 1)`.
- **Note**: Because `2 z_t' H_t K z_t = z_t' (H_t K + K' H_t') z_t`, the quadratic form
  coefficient matrix must symmetrize `2 H_t K` as `H_t K + K' H_t'`, placing
  `A \bar A M_{t+1,12} + (A B K_2 + (B^2 + D^2) K_1 K_2) M_{t+1,11} + (\bar A B + \rho \bar C D) K_1 M_{t+1,12}`
  in both off-diagonal entries. Without symmetrization, `M_t` becomes asymmetric at `t = T - 1` and
  its next-step recursion miscomputes the cross-state expectation at `t = T - 2`.
- **Counterexample and formalization**: `Papers.arxiv_2412_05906.lem_KLN_paper_counterexample` constructs
  a `T = 2` MV-ALM instance with `N \bar m = 2 \neq 1` on `correlatedWhiteNoiseStd` where
  `paperKLNMatrix` fails to match the true stochastic policy value `mvStochasticValue`.
  `Papers.arxiv_2412_05906.lem_KLN_repaired` (and `lem_KLN_repaired_of_ne_one`) proves the exact
  evaluation with the symmetrized matrix `repairedKLNMatrix`.

---

### 5. Section 4.1, Theorem 3 (`\label{thm:update}`, `LQMVL20250202.tex:464–494`)

- **Printed statement**: After `j \ge 1` policy-improvement steps, Theorem 3 writes the updated
  value quadratic form in the main text (`LQMVL20250202.tex:481`) using `M_{t+j}` rather than the
  `j`-step Riccati matrix `M_t^{t+j}` derived in Appendix F (`LQMVL20250202.tex:1860, 1968`), and
  writes `G_t^{-1} H_t'` (`LQMVL20250202.tex:490`) with second component
  `-\big(\frac{\bar A D - \rho B \bar C}{AD}\big)^{T-t-1} \frac{\bar A B + \rho \bar C D}{B^2 + D^2} \frac{M_{t+j,21}}{\bar m^{T-(t+j)}}`,
  so the policy mean `-G_t^{-1} H_t' (x_t; l_t)` (`475`) carries an overall `+` sign on
  `\frac{M_{t+j,21}}{\bar m^{T-(t+j)}} l_t`.
- **Note**: After `j` backward Bellman updates (`1 \le j \le T - t`), the `l_t` coefficient
  of `G_t^{-1} H_t'` has a `+` sign (so `-G_t^{-1} H_t' (x_t; l_t)` carries an overall `-` sign on
  `\frac{M_{t+j,21}}{\bar m^{T-(t+j)}} l_t`, which is positive `+4` when `M_{t+j,21} = -4 < 0`) and
  exponent `j - 1` (not `T - t - 1`), whereas the printed `-` inside `G_t^{-1} H_t'` flips the mean
  sign (`-16` vs `+4` in the counterexample below); similarly, at `j = 1` and `(x, l) = (1, 0)`,
  `z' M_{t+1} z \neq z' M_t^{t+1} z`.
- **Counterexample and formalization**: `Papers.arxiv_2412_05906.thm_update_paper_counterexample` proves
  at `j = 1, T = 3, t = 0` that both the printed policy `paperUpdatePolicy` (`-16` vs `+4`) and the
  main-text value display `paperUpdateValue` (`M_{1,00} = 1 \neq 1/2`) disagree with the
  Bellman-minimizing policy and rollout value. `Papers.arxiv_2412_05906.thm_update_repaired`,
  `thm_policy_improvement`, and `thm_policy_convergence` prove the `j`-step policy update, monotone
  improvement, and exact convergence in `j = T - t` iterations.

---

### 6. Section 4.2, Actor-Critic Parameterization & Gradients (`\label{eq:j_theta}`, `\label{eq:dtheta1}`–`\label{eq:dtheta5}`, `LQMVL20250202.tex:508–575`)

- **Printed statements**:
  1. Equation `\eqref{eq:j_theta}` (`LQMVL20250202.tex:512`) writes `+\sum_{j=t}^{T-1} \cdots` in
     the `l_t^2` coefficient `P_{t,22}` instead of `-\sum_{j=t}^{T-1} \cdots` from Proposition 1.
  2. Equation `\eqref{eq:pi_theta}` (`LQMVL20250202.tex:518`) writes mean
     `+\sqrt{(A^2 - \theta_1)\theta_4} x_t - (\theta_1 / \theta_2)^{T-t-1} \theta_3 \theta_4 y_t`
     and variance `\frac{\lambda}{2} \theta_4 \theta_1^{1 - t - T}`, whereas Proposition 1 has
     `-\frac{A B}{B^2 + D^2} x_t + (\theta_2 / \theta_1)^{T-t-1} \theta_3 \theta_4 l_t` and
     variance `\frac{\lambda}{2} \theta_4 \theta_1^{-(T - t - 1)} = \frac{\lambda}{2} \theta_4 \theta_1^{1 + t - T}`.
  3. Line `563` writes `-\sum_{j=t}^{T-1} \cdots` for `\partial P_{t,22}/\partial \theta_1` (matching
     the repaired `-\sum` sign in `P_{t,22}`), whereas lines `567, 569, 571, 573` write `+` on
     the `\sum_{j=t}^{T-1}` terms in `\partial P_{t,22}/\partial \theta_2, \theta_3, \theta_4, \theta_5`
     (inheriting `\eqref{eq:j_theta}`'s sign flip). In addition, line `565` writes
     `\partial P_{t,12} / \partial \theta_2 = +(T - t)\theta_2^{T-t-1}` (omitting `-` from
     `P_{t,12} = -\theta_2^{T-t}`), line `571` writes `\theta_3` instead of `\theta_3^2` in
     `\partial P_{t,22} / \partial \theta_4`, lines `551–555` (`\eqref{eq:dtheta3}`–`\eqref{eq:dtheta5}`)
     multiply `\partial P_{t,22}/\partial \theta_i` by `x_{t+1}^2, x_t^2` instead of
     `l_{t+1}^2, l_t^2`, and lines `549, 554` (`\eqref{eq:dtheta1}, \eqref{eq:dtheta4}`) omit the
     derivatives of the logarithmic constant terms in `J^\theta`.
- **Counterexample and formalization**:
  - `Papers.arxiv_2412_05906.paperParam_sign_counterexample` evaluates on `section5MarketMVALM`
    (exhibiting opposite policy mean sign at `t = 0`, `P_{0,22}` mismatch, and variance mismatch
    `\theta_1^{1 - t - T} \neq \theta_1^{1 + t - T}` at `t = 1`).
  - `Papers.arxiv_2412_05906.param_derivatives_paper_counterexample` refutes the printed
    derivative displays on concrete test parameters: (i)–(ii) `T = 2, t = 0, \theta = (1, 1, 2, 1, 1)`
    for `\partial P_{0,12}/\partial \theta_2` (`-2 \neq 2`) and `\partial P_{0,22}/\partial \theta_4`
    (`4 \neq 2`); (iii) `T = 1, t = 0, \lambda = 1, \theta = (1, 1, 1, 1, 1), (x, l) = (1, 0)`
    (`x_t^2` vs `l_t^2`, `0 \neq 1`); and (iv) `T = 1, t = 0, \lambda = 2, \theta = (1, 1, 1, 1, 1),
    (x, l) = (0, 0)` (logarithmic constant derivative
    `\partial(J_1^\theta - J_0^\theta)/\partial \theta_4 = 1 \neq 0`).
  - `Papers.arxiv_2412_05906.repairedParam_realizes_prop_Q`, `hasDerivAt_paramP00` through
    `hasDerivAt_paramValueConst_theta4`, `hasDerivAt_paramBellmanSampleLoss_theta1` through
    `hasDerivAt_paramBellmanSampleLoss_theta5`, and `hasDerivAt_paramBellmanExpectedLoss_theta1`
    through `hasDerivAt_paramBellmanExpectedLoss_theta5` prove exact realization of Proposition 1 and
    exact `HasDerivAt` sample and expected Bellman-loss gradients.

---

### 7. Minor Notational Typos in Section 4.2 and Section 5 (`LQMVL20250202.tex:580, 602, 615`)

- **Lagrange multiplier target (`LQMVL20250202.tex:580, 602`)**: Line `580` prints `- b` instead of
  the target surplus `- d` (which appears in `284` and Algorithm 1 line `602`; line `602` also
  omits parentheses around the summand `x_T^j + \gamma - l_T^j - d`). `lagrangeMultiplierStep`
  (`AlgorithmDesign.lean`) uses `d`.
- **Numerical market parameter display (`LQMVL20250202.tex:615`)**: Line `615` misprints
  `C = 0.2, \bar B = 0.1` instead of `D = 0.2, \bar C = 0.1` (matching the preceding prose in line
  `613`: *"one risky asset's annual return and volatility as $1.4$ and $0.2$. Also, we set each
  period's increment and liability volatility as $1.1$ and $0.1$"*, where `C = 0` in the MV-ALM
  dynamics and `D = 0.2`, `\bar C = 0.1` are the risky-asset and liability volatilities).
  `section5MarketMVALM` (`Defs.lean`) uses `D = 0.2, cBar = 0.1`.

## Source & Attribution

- **Title**: *Reinforcement Learning for a Discrete-Time Linear-Quadratic Control Problem with an Application*
- **Author(s)**: Lucky Li
- **Copyright**: Copyright © 2024 Lucky Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.05906 (`arXiv:2412.05906v2`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, lemma, proposition, theorem, algorithmic derivation, and
discrepancy counterexample in `Papers.arxiv_2412_05906` is verified strictly under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and
zero unproved conjecture or preprint hypotheses.

- **Sections 2–4 and Appendices A–F**: Formalizes the correlated discrete-time linear-quadratic
  (LQ) state dynamics, entropy-regularized exploratory control objective using `PaperLib`'s
  differential entropy (`InformationTheory.diffEntropy`) and Kullback-Leibler divergence
  (`InformationTheory.klDiv`), Appendix A conditional quadratic expectation identity, Section 2 dynamic programming verification and
  closed-form scalar-control solution, Section 3 discrete-time mean-variance
  asset-liability management (MV-ALM) reduction via Lagrange relaxation and coordinate shift, Section 4.1 policy evaluation, greedy Bellman policy
  update, multi-step policy iteration, strict policy improvement, and
  finite-time convergence in `T - t` iterations, together with Section 4.2 actor-critic
  parameterization, exact `HasDerivAt` gradients of the squared Bellman temporal-difference loss,
  and Lagrange multiplier stochastic approximation fixed-point characterization.
- **Section 5 (`Numerical Result`)**: Instantiates the paper's benchmark monthly market parameters
  (`section5MarketMVALM`, `T = 12`) to verify joint non-vacuity, strict policy improvement, and
  12-step convergence (`section5MarketMVALM_prop_Q_witness`, `section5MarketMVALM_witness`,
  `paperParam_sign_counterexample`). Empirical Monte Carlo training plots (`Figures 1–2`) and
  `Table 1` are outside the theorem statements.
- **Statement discrepancies**: Several printed formulas in `arXiv:2412.05906v2` omit the noise
  correlation factor `\rho` in off-diagonal quadratic terms, omit matrix symmetrization in policy
  evaluation, or carry sign/exponent slips in closed-form policy iteration and actor-critic
  displays. Both the printed expressions and their repaired counterparts (accompanied by explicit
  counterexamples on genuine Gaussian probability spaces) are formalized; see `## Formalization Notes`.

## Module Map

- `PaperLib/InformationTheory/Entropy/QuadraticGibbs.lean`: Paper-independent
  Gibbs-Kullback-Leibler variational identity (`InformationTheory.quadraticGibbs_eq_klDiv_add`,
  `InformationTheory.quadraticGibbs_ge`, `InformationTheory.quadraticGibbs_eq_iff`, and 1D
  `gaussianReal` specializations) for positive-definite quadratic forms plus differential entropy
  on `EuclideanSpace ℝ ι`, built on `PaperLib.InformationTheory.Entropy.MultivariateGaussian`.
- `Papers/arxiv_2412_05906.lean`: Root export module for `Papers.arxiv_2412_05906`.
- `Papers/arxiv_2412_05906/Defs.lean`: Correlated white-noise probability spaces
  (`CorrelatedWhiteNoise`, `StdGaussianPair`, `correlatedWhiteNoiseStd`), LQ and MV-ALM parameter
  structures (`LQControlParameters`, `MVALMParameters`), state transitions (`nextX`, `nextY`), and
  printed vs. repaired Riccati operators.
- `Papers/arxiv_2412_05906/BellmanStep.lean`: Conditional quadratic expectation identity
  (`\label{lem:P}`, `condQuadExpectation_eq_repairedRiccati`), one-step Bellman KL reduction
  (`bellmanStepObj_eq_klDiv_add`), and counterexample (`lemma_P_paper_counterexample`).
- `Papers/arxiv_2412_05906/OptimalLQ.lean`: Multi-period dynamic programming verification
  (`\label{thm:general}`, `thm_general_repaired`, `trajectoryValue_eq_policyValue`) and
  counterexample (`thm_general_paper_counterexample`).
- `Papers/arxiv_2412_05906/ClosedFormLQ.lean`: Closed-form scalar-control solution
  (`\label{thm:Q}`, `thm_Q_repaired`), two-dimensional Schur-complement degeneracy
  (`thm_Q_dim_two_degenerate`), counterexample (`thm_Q_paper_counterexample`), and
  `benchmarkMarketLQ` witness (`benchmarkMarketLQ_thm_Q_witness`).
- `Papers/arxiv_2412_05906/MeanVarianceALM.lean`: Wealth and liability dynamics, shifted-wealth
  and Lagrange-multiplier expectation identities (`mvShiftedWealth_step`,
  `mvLagrangeExpectation_eq`, `mvVariance_eq_shifted_expectation`), and Proposition 1
  (`\label{prop:Q}`, `prop_Q`).
- `Papers/arxiv_2412_05906/PolicyEvaluation.lean`: Exploratory Gaussian schedule evaluation
  (`\label{lem:KLN}`, `lem_KLN_repaired`, `lem_KLN_repaired_of_ne_one`) and symmetrization
  counterexample (`lem_KLN_paper_counterexample`).
- `Papers/arxiv_2412_05906/PolicyIteration.lean`: Greedy Bellman minimizer and `j`-step policy
  iteration (`\label{thm:update}`, `thm_update_repaired`, `thm_update_paper_counterexample`).
- `Papers/arxiv_2412_05906/PolicyConvergence.lean`: Monotone policy improvement
  (`thm_policy_improvement`), dynamic-programming bridges, finite-horizon convergence in `T - t`
  steps (`thm_policy_convergence`), and Section 5 witness (`section5MarketMVALM_witness`).
- `Papers/arxiv_2412_05906/AlgorithmDesign.lean`: Actor-critic parameterization
  (`\label{eq:j_theta}`, `repairedParam_realizes_prop_Q`,
  `paperParam_sign_counterexample`), rearranged Bellman zero-conditional-expectation identity
  (`\label{eq:Bellman}`, `mvBellmanTDError`, `mvBellmanTDError_condExp_eq_zero`,
  `mvBellmanTDError_optimal_eq_zero`), parameterized Bellman TD loss (`paramBellmanSampleLoss`,
  `paramBellmanExpectedLoss`), SGD update, and Lagrange multiplier update
  (`lagrangeMultiplierStep_fixed_point`).
- `Papers/arxiv_2412_05906/ParamDerivatives.lean`: Entrywise `HasDerivAt` derivatives of
  `repairedParamValueMatrix` and `paramValueConst` (`hasDerivAt_paramP00` through
  `hasDerivAt_paramValueConst_theta4`) and discrepancy counterexamples
  (`param_derivatives_paper_counterexample`).
- `Papers/arxiv_2412_05906/BellmanGradients.lean`: Concrete repaired sample and expected
  Bellman-loss gradient equations (`\label{eq:dtheta1}`–`\label{eq:dtheta5}`,
  `hasDerivAt_paramBellmanSampleLoss_theta1`–`theta5`,
  `hasDerivAt_paramBellmanExpectedLoss_theta1`–`theta5`) and Section 5 witness
  (`section5MarketMVALM_expectedGradient_witness`).
