# Model-Free Stochastic Linear Quadratic Design by Semidefinite Programming (`arXiv:2412.17230v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the discrete-time discounted stochastic linear-quadratic (SLQ) control and model-free semidefinite programming (SDP) theory from Jing Guo, Xiushan Jiang, and Weihai Zhang, *Model-free stochastic linear quadratic design by semidefinite programming*.

## Formalization Notes

The notes below record seven mathematical discrepancies identified while formalizing Jing Guo, Xiushan Jiang, and Weihai Zhang, *Model-free stochastic linear quadratic design by semidefinite programming* (`arXiv:2412.17230v1`, `Model-free_SLQ.tex`). For every item, the repository includes both a compiling Lean counterexample on genuine intended-domain carriers and a sharp amended theorem proved under standard Lean axioms.

### 1. Discounted Stein Eigenvalue Ratio in Lemma 1(iii)

- **Source location**: `arXiv:2412.17230v1`, Section 2, Lemma 1(iii) (`Model-free_SLQ.tex:287–296`).
- **Note**: Lemma 1 asserts that mean-square stability ($\rho(A) < 1$) is equivalent to the condition: *"when $r > 1 - \frac{\lambda_{\min}(Z)}{\lambda_{\max}(A^\top S A)}$, for each given $Z \succ 0$, there exists a unique $S \succ 0$, such that $r A^\top S A + Z = S$."*
  1. When $A = 0$ (or $A^\top S A = 0$), $\lambda_{\max}(A^\top S A) = 0$, so the ratio $\frac{\lambda_{\min}(Z)}{\lambda_{\max}(A^\top S A)}$ divides by zero.
  2. For a fixed discount factor $r \in (0, 1)$, the inequality $r > 1 - \frac{\lambda_{\min}(Z)}{\lambda_{\max}(A^\top S A)}$ (in product form $(1 - r)\lambda_{\max}(A^\top S A) < \lambda_{\min}(Z)$) is *sufficient* for $\rho(A) < 1$ whenever $S \succ 0$ solves $r A^\top S A + Z = S$, and holds for all $r$ *sufficiently close to $1$* when $\rho(A) < 1$, but is *not* necessary at an arbitrary fixed $r \in (0, 1)$. For instance, the nilpotent matrix $A = \begin{bmatrix} 0 & 10 \\ 0 & 0 \end{bmatrix}$ has $\rho(A) = 0 < 1$ (hence is MSS), yet at $Z = I_2$ and $r = \frac{1}{2}$ the unique solution $S = \operatorname{diag}(1, 51) \succ 0$ satisfies $\lambda_{\min}(Z) = 1$ and $\lambda_{\max}(A^\top S A) = 100$, giving $r = \frac{1}{2} < \frac{99}{100} = 1 - \frac{\lambda_{\min}(Z)}{\lambda_{\max}(A^\top S A)}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_17230.erratum1_lemma1_zero_matrix` (`Witnesses.lean`)
  - `Papers.arxiv_2412_17230.erratum1_lemma1_necessity_fin_two` (`Witnesses.lean`)
- **Amended theorems**:
  - `Papers.arxiv_2412_17230.isSchurStable_of_discountedStein_bound` (`StochasticSystem.lean`, non-circular product form)
  - `Papers.arxiv_2412_17230.exists_near_one_discountedStein_bound_of_isSchurStable` (`StochasticSystem.lean`)

### 2. Undiscounted Admissibility of the Fixed-$r$ DARE Gain $L^*$

- **Source location**: `arXiv:2412.17230v1`, Section 2, Problem 1 and DARE (3) (`Model-free_SLQ.tex:297–352`).
- **Note**: Admissibility ($L \in \mathcal{L}$) is defined via undiscounted mean-square stability ($\rho(A + B L) < 1$), whereas for $r \in (0, 1)$ the discounted DARE (3) guarantees only discounted Schur stability $\rho(\sqrt{r}(A + B L^*)) < 1$. Although the narrative remarks that $r \in (0, 1)$ is assumed "close to $1$ throughout the paper," no threshold is included in Problem 1 or DARE (3). At a fixed $r \in (0, 1)$ not sufficiently close to $1$, $L^*$ can fail to stabilize $A + B L^*$: on the stabilizable and detectable scalar system $A = \frac{6}{5}$, $B = \frac{1}{10}$, $Q = 1$, $R = 10000$, $r = \frac{1}{2}$, we have $\sqrt{r}|A + B L^*| < 1$ while $A + B L^* > 1$, so $L^* \notin \mathcal{L}$.
- **Lean counterexample**:
  - `Papers.arxiv_2412_17230.erratum2_discountedLStar_not_admissible_fin_one` (`Witnesses.lean`)
- **Amended theorems**:
  - `Papers.arxiv_2412_17230.problem1_optimal_discountAdmissible` (`StochasticSystem.lean`, exact optimality over all discount-admissible gains for every $r \in (0, 1)$)
  - `Papers.arxiv_2412_17230.eventually_isAdmissibleGain_discountedLStar` (`DiscountedDARE.lean`) and `Papers.arxiv_2412_17230.problem1_optimal_admissible_near_one` (`StochasticSystem.lean`, optimality over $\mathcal{L}$ for all $r \in (r_0, 1)$ sufficiently close to $1$)

### 3. Strict Positive-Definiteness Constraint $S \succ 0$ in Primal Problem 2

- **Source location**: `arXiv:2412.17230v1`, Section 3.1, Problem 2 and Proposition 1 (`Model-free_SLQ.tex:408–463`).
- **Note**: Problem 2 imposes $S \succ 0$ alongside the lifted Lyapunov equation $r A_L S A_L^\top + \bar{L} X_0 \bar{L}^\top + \frac{r}{1-r}\bar{L}\Sigma\bar{L}^\top = S$, and the proof of Proposition 1 claims that $X_0 + \frac{r}{1-r}\Sigma \succ 0$ implies $\bar{L}\left(X_0 + \frac{r}{1-r}\Sigma\right)\bar{L}^\top \succ 0$. Whenever the control space has dimension $m \ge 1$, the matrix $\bar{L} = \begin{bmatrix} I_n \\ L \end{bmatrix} \in \mathbb{R}^{(n+m)\times n}$ has rank $n < n + m$, so every vector in $\ker(\bar{L}^\top) \setminus \{0\}$ lies in $\ker(S)$, making $S \succ 0$ impossible for every $(L, S)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_17230.not_problem2LiteralFeasible` (`PrimalDual.lean`)
  - `Papers.arxiv_2412_17230.erratum3_fromRows_conj_not_posDef`, `Papers.arxiv_2412_17230.erratum3_problem2_posDef_infeasible`, and `Papers.arxiv_2412_17230.erratum3_problem2_infeasible_fin_one` (`Witnesses.lean`)
- **Amended theorems**:
  - `Papers.arxiv_2412_17230.proposition1_problem2_equiv` and `Papers.arxiv_2412_17230.proposition1_admissible_near_one` (`PrimalDual.lean`, relaxing $S \succ 0$ to $S \succeq 0$ in `Problem2Feasible`)

### 4. Positive-Definite Extension $\bar{F}_{22}$ in Theorem 1, Situation 2

- **Source location**: `arXiv:2412.17230v1`, Section 3.2, proof of Theorem 1, Situation 2 (`Model-free_SLQ.tex:556–596`).
- **Note**: When $F_{22} \succeq 0$ is singular with $\mathbb{R}(F_{22}) \supseteq \mathbb{R}(F_{12}^\top)$, the proof perturbs $F_{22}$ to $\bar{F}_{22} = U_q \Lambda_q U_q^\top + U_{m-q} \Lambda_{m-q} U_{m-q}^\top \succ 0$ ($\Lambda_{m-q} \succ 0$) and concludes that every dual candidate with $F_{22} \succeq 0$ can be replaced by one with $\bar{F}_{22} \succ 0$ achieving the same objective. While $\bar{F}_{22}$ preserves the Schur complement $F_{11} - F_{12} F_{22}^\dagger F_{12}^\top = F_{11} - F_{12} \bar{F}_{22}^{-1} F_{12}^\top$ and therefore the dual objective, $-F$ enters negatively in the Bellman LMI $r [A\ B]^\top (F_{11} - F_{12} \bar{F}_{22}^{-1} F_{12}^\top) [A\ B] - \bar{F} + W \succeq 0$, so increasing $F_{22}$ to $\bar{F}_{22}$ can violate LMI feasibility.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_17230.witness_situation2_extension_violates_lmi` (`PrimalDual.lean`)
  - `Papers.arxiv_2412_17230.erratum4_situation2_perturbation_fails_fin_one` and `Papers.arxiv_2412_17230.erratum4_situation2_perturbation_fails_posDef_fin_one` (`Witnesses.lean`)
- **Formalized statement**:
  - `Papers.arxiv_2412_17230.theorem1_situation2` (`PrimalDual.lean`, proving the global dual upper bound $\mathcal{D}_2(F) \le \operatorname{tr}(M_0 P^*)$ directly by evaluating $\mathscr{L}_2(L, F)$ at $L = L^*$)

### 5. Missing Strict Constraint $F_{22} \succ 0$ in Problem 4 and Proposition 2

- **Source location**: `arXiv:2412.17230v1`, Section 3.2, Proposition 2 and Problem 4 (`Model-free_SLQ.tex:778–804`).
- **Note**: Problem 4 drops the explicit constraint $F_{22} \succ 0$ of Problem 3, and the proof of Proposition 2 states that $F_{22} \succ 0$ is implicitly enforced by $\begin{bmatrix} F_{11} - M & F_{12} \\ F_{12}^\top & F_{22} \end{bmatrix} \succeq 0$. That LMI only enforces $F_{22} \succeq 0$: for every valid system with $m \ge 1$, the pair $(F, M) = (\operatorname{fromBlocks}(P^*, 0, 0, 0), P^*)$ is feasible for literal Problem 4 and attains the optimal value $\operatorname{tr}(P^*)$, yet $F_{22} = 0$ is singular and Algorithm 1's formula $-(F^*_{22})^{-1}(F^*_{12})^\top$ evaluates to $0 \ne L^*$ whenever $L^* \ne 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_17230.problem4Feasible_singular_zero_optimal` and `Papers.arxiv_2412_17230.exists_problem4_singular_optimal_and_nonunique_fin_one` (`DualSDP.lean`)
  - `Papers.arxiv_2412_17230.erratum5_problem4_singular_optimal_fin_one` (`Witnesses.lean`)
- **Amended theorems**:
  - `Papers.arxiv_2412_17230.problem3Feasible_iff_problem4StrictFeasible` and `Papers.arxiv_2412_17230.algorithm1_gain_eq_discountedLStar` (`DualSDP.lean`, restoring $F_{22} \succ 0$ in `Problem4StrictFeasible`)

### 6. Non-Uniqueness of Optimal $F^*$ in Theorem 2

- **Source location**: `arXiv:2412.17230v1`, Section 3.2, Theorem 2 (`Model-free_SLQ.tex:635–772`).
- **Note**: Theorem 2 asserts that $(F^*, M^*)$ is the optimal point of Problem 3 and concludes $F^* = H^*$ and $M^* = P^*$. When $M_0 \succ 0$, every maximizer $(F, M)$ of Problem 3 uniquely determines $M = P^*$, the Schur complement $F_{11} - F_{12} F_{22}^{-1} F_{12}^\top = P^*$, and the optimal gain $-F_{22}^{-1} F_{12}^\top = L^*$. However, $F$ itself is not unique whenever $m \ge 1$: subtracting any positive semidefinite rank-deficient perturbation $\begin{bmatrix} -L^* \\ I_m \end{bmatrix} \Delta \begin{bmatrix} -L^* \\ I_m \end{bmatrix}^\top$ with $0 \prec \Delta \prec H^*_{22}$ preserves Problem 3 feasibility and attains the same maximum objective $\operatorname{tr}(M_0 P^*)$ with $F \ne H^*$.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_17230.problem3Feasible_optimal_ne_discountedHStar` (`DualSDP.lean`)
  - `Papers.arxiv_2412_17230.erratum6_problem3_nonunique_fin_one` (`Witnesses.lean`)
- **Amended theorems**:
  - `Papers.arxiv_2412_17230.problem3_optimal_unique_PStar_LStar` and `Papers.arxiv_2412_17230.problem3_optimal_unique_noiseCovariance` (`DualSDP.lean`, establishing uniqueness of $M^* = P^*$, $\operatorname{schurElim}(F^*) = P^*$, and $-(F^*_{22})^{-1}(F^*_{12})^\top = L^*$)

### 7. Off-Diagonal Cross-Terms and Multi-Trajectory Averaging in Section 4 (Theorem 3 / Problem 5)

- **Source location**: `arXiv:2412.17230v1`, Section 4, empirical expectation approximation and Theorem 3 / Problem 5 (`Model-free_SLQ.tex:851–951`).
- **Note**:
  1. *Off-diagonal cross-terms in $\mathbb{E}[Y^\top S Y]$*: Expanding $Y = [A\ B] Z + \mathcal{W}$ yields two additional cross-terms $\mathbb{E}[Z^\top [A\ B]^\top S \mathcal{W}] + \mathbb{E}[\mathcal{W}^\top S [A\ B] Z]$. Under causal/adapted noise ($\pmb{w}_k$ independent of $(\pmb{x}_k, \pmb{u}_k)$ and zero-mean), these cross-terms vanish on the diagonal ($k = j$), so $\operatorname{diag}(\mathbb{E}[Y^\top S Y]) = \operatorname{diag}(\mathbb{E}[Z^\top [A\ B]^\top S [A\ B] Z] + \mathbb{E}[\mathcal{W}^\top S \mathcal{W}])$. Off the diagonal ($k \ne j$), future states $\pmb{x}_{\max(k,j)}$ depend on earlier noise $\pmb{w}_{\min(k,j)}$, so off-diagonal cross-terms are generally nonzero.
  2. *Averaged vs. per-trajectory LMI across $l \ge 2$ trajectories*: For $l = 1$ (under exact expectation / noise-free data $\Sigma = 0$ and $F_{22} \succ 0$), full row rank of $Z^{(1)}$ makes Problem 5 equivalent to Problem 3. For $l \ge 2$, however, averaging $(Z^{(i)})^\top M_F Z^{(i)}$ across trajectories allows positive and negative directions to cancel even when every $Z^{(i)}$ has full row rank, yielding a strictly larger SDP maximum than $\operatorname{tr}(P^*)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_17230.witness_offDiag_crossTerm_ne_zero` (`DataDriven.lean`), `Papers.arxiv_2412_17230.erratum7_off_diagonal_crossterm_fin_one`, and `Papers.arxiv_2412_17230.erratum7_off_diagonal_crossterm_assumption1_fin_one` (`Witnesses.lean`)
  - `Papers.arxiv_2412_17230.witness_problem5_multi_traj_gap` (`DataDriven.lean`) and `Papers.arxiv_2412_17230.erratum7_averaged_l2_counterexample_fin_one` (`Witnesses.lean`)
- **Amended theorems**:
  - `Papers.arxiv_2412_17230.expected_dataNextState_quad_apply_eq`, `Papers.arxiv_2412_17230.expected_dataNextState_quad_diag_eq`, and `Papers.arxiv_2412_17230.expected_problem5SchurSum_diag_eq` (`DataDriven.lean`)
  - `Papers.arxiv_2412_17230.problem5StrictFeasible_iff_problem3Feasible_of_one` and `Papers.arxiv_2412_17230.theorem3_algorithm2_recovery` (`DataDriven.lean`, single-trajectory equivalence and recovery)
  - `Papers.arxiv_2412_17230.problem5TrajectoryFeasible_iff_problem3Feasible` and `Papers.arxiv_2412_17230.theorem3_trajectory_recovery` (`DataDriven.lean`, per-trajectory equivalence and recovery for arbitrary $l \ge 1$)

## Source & Attribution

- **Title**: *Model-free stochastic linear quadratic design by semidefinite programming*
- **Author(s)**: Jing Guo, Xiushan Jiang, Weihai Zhang
- **Copyright**: Copyright © 2024 Jing Guo, Xiushan Jiang, Weihai Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.17230 (`arXiv:2412.17230v1`, submitted 2024-12-22); arXiv `math.OC` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized content**:
  - **Section 2 (Discounted DARE, MSS, Problem 1, and Optimal Q-Function)**: Discrete-time SLQ dynamics with additive Gaussian noise, canonical `Measure.infinitePi` realization of Assumption 1, mean-square stability equivalence (`isMSS_iff_isSchurStable`, `isMSS_iff_spectralRadius_lt_one`) and non-circular discounted Stein bounds (Lemma 1), unique stabilizing discounted DARE solution `discountedPStar`, optimal gain `discountedLStar`, Q-function block matrix `discountedHStar`, global optimality in Problem 1 (`problem1_optimal_discountAdmissible` and near-unit `problem1_optimal_admissible_near_one`), and Bellman / global minimization identities for the optimal Q-function (Lemma 2).
  - **Section 3.1 (Primal Reformulation — Problem 2 & Proposition 1)**: Lifted augmented dynamics, Schur/MSS equivalence (`isMSS_augmentedClosedLoop_iff`), proof of infeasibility of strict $S \succ 0$ when $m \ge 1$ (`not_problem2LiteralFeasible`), repaired $S \succeq 0$ reformulation (`Problem2Feasible`), exact equivalence with Problem 1 (`proposition1_problem2_equiv`), and near-unit admissibility (`proposition1_admissible_near_one`).
  - **Section 3.2 (Lagrangian Dual, KKT Optimality, & Model-Based SDP — Theorems 1–2, Proposition 2, Algorithm 1)**: Full three-situation Lagrangian dual derivation (`theorem1_situation1`, `theorem1_situation2`, `theorem1_situation3`), slack-variable equivalence (`theorem1_slack_equivalence`), strong duality (`theorem1_primalDual_strong_duality`), explicit KKT multipliers `G₁Hat`, `G₂Hat`, `G₃Hat` (`theorem2_kkt_certificate`), Loewner and objective upper bounds, unique recovery of $(P^*, L^*)$ (`problem3_optimal_unique_PStar_LStar`), strict LMI equivalence (`problem3Feasible_iff_problem4StrictFeasible`), and model-based SDP recovery (`algorithm1_gain_eq_discountedLStar`).
  - **Section 4 (Data-Driven Model-Free SDP — Theorem 3 & Algorithm 2)**: Trajectory data matrices (`dataStateInputMat`, `dataNextStateMat`, `dataNoiseMat`), exact $N \times N$ and diagonal stochastic expectation decompositions (`expected_dataNextState_quad_apply_eq`, `expected_dataNextState_quad_diag_eq`, `expected_problem5SchurSum_diag_eq`), block-diagonal Problem 5 LMI equivalence (`problem5Constraint1_posSemidef_iff`), full-row-rank congruence equivalence, and optimal gain recovery for single trajectories (`theorem3_algorithm2_recovery`) and per-trajectory multi-trajectory constraints (`theorem3_trajectory_recovery`).
  - **Section 5 (Simulation Systems & Intended-Domain Counterexamples)**: Zero-order-hold discretization (`Dynamics.zohStateMat`, `Dynamics.zohInputMat`) and Gaussian/detectability specifications for Example 1 (6D turbocharged diesel engine), open-loop instability, cycle-Laplacian coercivity, and closed-loop stabilization proofs for Example 2 (4D unstable system), and compiling counterexamples for all seven statement discrepancies documented in `## Formalization Notes`.
- **Outside formal theorem scope**: Empirical MATLAB/CVX/Mosek floating-point solver runs and Monte Carlo trajectory plots reported in Section 5 Figures 1–3, as well as floating-point matrix-exponential numerical entries of $(A, B)$ and $L^*$ in Section 5.1 Example 1, are numerical experiments rather than formal mathematical theorems.

## Module Overview & Section Mapping

| Paper Section (`Model-free_SLQ.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (DARE (3), Lemma 2) | [`DiscountedDARE.lean`](Papers/arxiv_2412_17230/DiscountedDARE.lean) | `IsAdmissibleGain`, `IsDiscountAdmissibleGain`, `discountedRiccatiStep`, `discountedPStar`, `discountedLStar`, `discountedHStar`, `discountedHStar_schur_eq_discountedPStar`, `discountedHStar_bellman_eq_zero`, `slqCostStein_eq_completion_of_squares`, `eventually_isAdmissibleGain_discountedLStar` |
| Section 2 (System (1), Assumptions 1–2, Lemma 1, Problem 1, Lemma 2) | [`StochasticSystem.lean`](Papers/arxiv_2412_17230/StochasticSystem.lean) | `slqState`, `closedLoopState`, `Assumption1`, `canonicalAssumption1`, `IsMSS`, `isMSS_iff_isSchurStable`, `isSchurStable_of_discountedStein_bound`, `slqCostFunctional_eq_slqCostStein`, `problem1_optimal_discountAdmissible`, `problem1_optimal_admissible_near_one`, `lemma2_optimalQFunction_eq`, `lemma2_optimalQFunction_min`, `lemma2_optimalQFunction_closedLoop` |
| Section 3.1 (Augmented System, Problem 2, Prop. 1) & Section 3.2 (Thm. 1, Problem 3) | [`PrimalDual.lean`](Papers/arxiv_2412_17230/PrimalDual.lean) | `augmentedFeedbackLift`, `augmentedClosedLoop`, `isMSS_augmentedClosedLoop_iff`, `Problem2LiteralFeasible`, `Problem2Feasible`, `not_problem2LiteralFeasible`, `proposition1_problem2_equiv`, `theorem1_situation1`, `theorem1_situation2`, `theorem1_situation3`, `theorem1_slack_equivalence`, `theorem1_primalDual_strong_duality` |
| Section 3.2 (Problem 3, Thm. 2, Prop. 2, Problem 4, Algorithm 1) | [`DualSDP.lean`](Papers/arxiv_2412_17230/DualSDP.lean) | `schurElim`, `Problem3Feasible`, `dualObjective`, `Problem4Feasible`, `Problem4StrictFeasible`, `problem3Feasible_iff_problem4StrictFeasible`, `theorem2_kkt_certificate`, `problem3_optimal_unique_PStar_LStar`, `problem3_strong_duality_slqCostStein`, `algorithm1_gain_eq_discountedLStar` |
| Section 4 (Thm. 3, Problem 5, Algorithm 2) | [`DataDriven.lean`](Papers/arxiv_2412_17230/DataDriven.lean) | `dataStateInputMat`, `dataNextStateMat`, `dataNoiseMat`, `expected_dataNextState_quad_apply_eq`, `expected_dataNextState_quad_diag_eq`, `expected_problem5SchurSum_diag_eq`, `Problem5Feasible`, `Problem5StrictFeasible`, `Problem5TrajectoryFeasible`, `HasFullRowRank`, `theorem3_algorithm2_recovery`, `theorem3_trajectory_recovery` |
| Section 5.1–5.2 (Examples 1 & 2) & `## Formalization Notes` Witnesses | [`Witnesses.lean`](Papers/arxiv_2412_17230/Witnesses.lean) | `ex1A`, `ex1B`, `ex1_isDetectable`, `ex1_assumption1`, `ex2A`, `ex2Q`, `ex2A_not_isMSS`, `ex2_isAdmissibleGain_discountedLStar`, `erratum1_*` – `erratum7_*` |
