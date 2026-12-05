# Primal-Dual Spectral Representation for Off-policy Evaluation (`arXiv:2410.17538v1`)

Lean 4 formalization of the mathematical theory, algorithms, representation learning bounds, and finite-sample off-policy evaluation (OPE) guarantees from *"Primal-Dual Spectral Representation for Off-policy Evaluation"* (`arXiv:2410.17538v1`).

## Source & Attribution

- **Title**: *Primal-Dual Spectral Representation for Off-policy Evaluation*
- **Author(s)**: Yang Hu, Tianyi Chen, Na Li, Kai Wang, Bo Dai
- **Copyright**: Copyright © 2024 Yang Hu, Tianyi Chen, Na Li, Kai Wang, Bo Dai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.17538 (`arXiv:2410.17538v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical Coverage**: Covers all compiled mathematical definitions, standing assumptions, lemmas, propositions, theorems, corollaries, and algorithmic remarks from Sections 2–4 and Appendices A.2–A.5 of `arXiv:2410.17538v1` (pinned to v1). Empirical benchmark experiments and training curves (`sections/05-experiment.tex`, `sections/A1-experiments.tex`) and non-theorem framing sections (`sections/00-frontmatters.tex`, `sections/01-introduction.tex`, `sections/06-backmatters.tex`) contain empirical results and expository discussion rather than mathematical theorems.
- **Discrepancies & Sharp Repairs**: Seven mathematical discrepancies identified in the preprint (normalization prefactors in the Simulation Lemma, missing $\gamma$ / span realizability / dual cone in regularized minimax DICE, Hoeffding/Bernstein $\log$ constants and quadratic fast-rate regression variance factor, continuous-measure density bounds $d^{\pi_b}, \hat{P}^\pi \le 1$, candidate-kernel saddle realizability and dual nonnegativity in dataset error, uniform covering-number convergence over $(\theta_Q, \omega_d)$ and $\mathcal{F}$, and contrastive vs. paired-target OLS rates) are documented with genuine-carrier counterexamples in [`Counterexamples.lean`](Papers/arxiv_2410_17538/Counterexamples.lean) and [Formalization Notes](#formalization-notes), alongside sharp repaired theorems proved end-to-end.
- **Joint Non-Vacuity**: [`NonVacuity.lean`](Papers/arxiv_2410_17538/NonVacuity.lean) (`spectralDICE_joint_nonvacuity`) constructs a non-degenerate 4-state-action MDP, 2-element realizable candidate family, Remark 1 closed-ball domains, and an explicit joint product probability space satisfying all standing assumptions and both the OLS and NCE sample complexity corollaries simultaneously for arbitrary `M₀, N > 0` and `δ > 0`.

## Module Map

### Supporting Reusable `PaperLib` Modules
- [`PaperLib.InformationTheory.FDivergence.VariationalDuality`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/FDivergence/VariationalDuality.lean): Fenchel–Legendre variational duality for $f$-divergences (`InformationTheory.fDiv`).
- [`PaperLib.Statistics.Sequential.MartingaleMLE`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Sequential/MartingaleMLE.lean): Sequential and i.i.d. conditional-density maximum likelihood estimation PAC bounds via martingale exponential supermartingales.

### Paper Modules (`Papers.arxiv_2410_17538`)
- [`Papers/arxiv_2410_17538.lean`](Papers/arxiv_2410_17538/): Top-level export module.
- [`Occupancy.lean`](Papers/arxiv_2410_17538/Occupancy.lean): Measure-theoretic MDP transition/policy densities, Markov kernels, `saTrajectoryLaw`, importance-sampling ratio (`is_change_of_variable`), and discounted occupancy measures (`saOccupancy`, `saOccupancy_bellman_of_lt_top`).
- [`Value.lean`](Papers/arxiv_2410_17538/Value.lean): Occupancy telescoping, $Q_P^\pi$, $V_P^\pi$, normalized and unnormalized policy value, Bellman fixed-point equations, occupancy-reward duality (`policyValue_eq_occupancy_reward`), and MDP Simulation Lemma (`simulation_lemma`, `simulation_lemma_unnormalized`).
- [`Defs.lean`](Papers/arxiv_2410_17538/Defs.lean): Feature spaces `FeatureVec d := EuclideanSpace ℝ (Fin d)`, `IsNaiveSpectralRep`, `IsPrimalDualSpectralRep`, `primalDualDualFeature`, `candidateSATransition`, and Assumptions 1–5 (`HasLowRankReward`, `HasInitialRepresentation`, `HasConcentratability`, `IsRealizableFamily`, `HasOLSRegularity`, `HasNCERegularity`).
- [`SpectralRepresentation.lean`](Papers/arxiv_2410_17538/SpectralRepresentation.lean): Linear representations of $Q_P^\pi$, $d_P^\pi$, $\zeta$ (`linear_representation_Q_d`), primal-dual DICE saddle-point theorem (`lp_formulation_representation`), behavior-policy ratio failure under naive factorization (`saOccupancy_eq_inner_naive`), $f$-divergence duality (`f_divergence_duality`), and regularized minimax DICE (`regularized_spectralDICE_saddle`).
- [`TechnicalLemmas.lean`](Papers/arxiv_2410_17538/TechnicalLemmas.lean): Minimax difference (`min_max_diff_le_set`), Hoeffding and Bernstein concentration bounds (`hoeffding_concentration`, `bernstein_concentration_two_sided`), fast-rate PAC regression (`pac_regression_fast_rate` with `cRegOLS`), and sequential/i.i.d. conditional MLE bounds (`pac_mle_iid_log`).
- [`RepLearn.lean`](Papers/arxiv_2410_17538/RepLearn.lean): OLS and NCE representation learning objectives, optimality (`nce_solution`), and PAC learning bounds (`ols_learning_error_regression`, `ols_learning_error_regression_count`, `ols_contrastive_learning_error`, `nce_learning_error`, `nce_learning_error_count`).
- [`ErrorDecomposition.lean`](Papers/arxiv_2410_17538/ErrorDecomposition.lean): General state-action kernel value functions, Remark 1 bounded domains (`dicePrimalDomain`, `diceDualDomain`), candidate-kernel saddle realizability (`IsCandidateSaddle`, `isCandidateSaddle_true_kernel`), representation error (`complexity_representation_error_sa`, `complexity_representation_error`), and dataset error (`complexity_dataset_error_sa`, `complexity_dataset_error`).
- [`StatisticalError.lean`](Papers/arxiv_2410_17538/StatisticalError.lean): Empirical SpectralDICE Lagrangians and estimator (`spectralDICEEstimator`) and uniform Hoeffding + `TauCeti` covering-number statistical error bounds (`complexity_statistical_error_finite`, `complexity_statistical_error_uniform_family`, `complexity_statistical_error_uniform_family_fullEmpirical`).
- [`SampleComplexity.lean`](Papers/arxiv_2410_17538/SampleComplexity.lean): Main SpectralDICE OPE theorem (`spectralDICE_main_theorem`, `spectralDICE_main_theorem_fullEmpirical`, `spectralDICE_main_theorem_finite`), OLS and NCE sample complexity corollaries (`spectralDICE_ols_sample_complexity_regression`, `spectralDICE_ols_sample_complexity_count`, `spectralDICE_ols_sample_complexity_contrastive`, `spectralDICE_nce_sample_complexity`, `spectralDICE_nce_sample_complexity_count`), and geometric-horizon trajectory sampling identities (`discounted_trajectory_sampling_eq_saOccupancy`, `discounted_trajectory_sampling_pair_eq`).
- [`Counterexamples.lean`](Papers/arxiv_2410_17538/Counterexamples.lean): Explicit genuine-carrier counterexamples for all seven discrepancies logged in [Formalization Notes](#formalization-notes).
- [`NonVacuity.lean`](Papers/arxiv_2410_17538/NonVacuity.lean): Joint consistency and non-vacuity theorem (`spectralDICE_joint_nonvacuity`).
- [Formalization Notes](#formalization-notes): Detailed log of source mathematical discrepancies, counterexamples, and repaired theorems.

## Formalization Notes

This section records mathematical discrepancies identified during formalization of Yang Hu, Tianyi Chen, Na Li, Kai Wang, and Bo Dai, *"Primal-Dual Spectral Representation for Off-policy Evaluation"* (`arXiv:2410.17538v1`), together with their Lean 4 counterexamples (`Papers/arxiv_2410_17538/Counterexamples.lean`) and sharp repaired theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Simulation Lemma Normalization Prefactor (Lemma 20, `sections/A5-technical.tex:155, 169`)
* **Discrepancy**: In `arXiv:2410.17538v1`, Section 2 (`sections/02-settings.tex`, lines 19–21) defines the normalized policy value $\rho_P(\pi) = (1 - \gamma)\mathbb{E}_{\mu_0}[V_P^\pi] = \mathbb{E}_{d_P^\pi}[r]$. However, the proof of Lemma 20 (`sections/A5-technical.tex`, lines 155 and 169) writes $\rho_P(\pi) = (1 - \gamma)^{-1}\mathbb{E}_{d_P^\pi}[r]$ and $\rho_{\hat{P}}(\pi) = \mathbb{E}_{\mu_0,\pi}[Q_{\hat{P}}^\pi]$, yielding the unnormalized prefactor $\gamma / (1 - \gamma)$ rather than $\gamma$ for normalized $\rho_P(\pi)$ (and similarly affecting Lemma 9 by $(1 - \gamma)^{-1}$).
* **Counterexample**: `Papers.arxiv_2410_17538.simulation_lemma_prefactor_counterexample` (`Counterexamples.lean`) exhibits a 2-state, 1-action MDP with $\gamma = 1/2$ on which $\rho_{\hat{P}}(\pi) - \rho_P(\pi) = 1/2 \ne 1 = \frac{\gamma}{1 - \gamma}\mathbb{E}_{d_P^\pi}[\langle (\hat{P} - P)(\cdot \mid s, a), V_{\hat{P}}^\pi \rangle]$.
* **Repair**: `Value.lean` proves both `simulation_lemma` (prefactor $\gamma$ for normalized `policyValue`) and `simulation_lemma_unnormalized` (prefactor $\gamma / (1 - \gamma)$ for `unnormalizedPolicyValue`); `ErrorDecomposition.lean` proves `complexity_representation_error_sa`, `complexity_representation_error`, and `complexity_representation_error_unnormalized`.

---

### 2. Regularized Minimax Lemma Operator, Dual Cone, and Span Realizability (Lemma 5, `sections/A2-representation.tex:73-81`)
* **Discrepancy**: In the regularized minimax derivation (Lemma 5, Appendix A.2, `sections/A2-representation.tex:73-81`):
  1. It writes $(\mathcal{I} - \mathcal{P}^\pi)^{-1}$ (line 76) instead of $(\mathcal{I} - \gamma\mathcal{P}^\pi)^{-1}$, whereas $\mathcal{I} - \mathcal{P}^\pi$ is always singular because constant functions lie in $\ker(\mathcal{I} - \mathcal{P}^\pi)$.
  2. It omits nonnegativity $0 \le \langle \mu^\pi, \omega_d \rangle$ on the dual domain and linear realizability $(\mathcal{I} - \gamma\mathcal{P}^\pi)^{-1}(f' \circ \zeta) \in \mathrm{span}(\phi)$ for the primal shift $\theta_f$.
* **Counterexamples**:
  * `Papers.arxiv_2410_17538.I_sub_saTransition_singular` (`Counterexamples.lean`) proves $1 \ne 0$ satisfies $(\mathcal{I} - \mathcal{P}^\pi)1 = 0$ on every nonempty MDP.
  * `Papers.arxiv_2410_17538.regularized_minimax_counterexample` (`Counterexamples.lean`) exhibits a 1-state, 2-action MDP satisfying all standing assumptions with $f(t) = (t-1)^2/2$, $\lambda = 1$, $\gamma = 1/2$, where both unconstrained and nonnegative-cone minimax values equal $1/2 \ne 3/8 = \rho_P(\pi) - \lambda D_f(d_P^\pi \| d_P^{\pi_b})$ and the saddle dual parameter yields $\langle \mu^\pi(\cdot, \mathrm{true}), \omega_{\mathrm{reg}}^\star \rangle = 1 \ne 3/2 = \zeta(\cdot, \mathrm{true})$.
* **Repair**: `SpectralRepresentation.lean` (`regularized_spectralDICE_saddle`) formalizes the saddle-point and $f$-divergence identity under $\theta_{\mathrm{reg}}^\star = \theta_Q^\star - \lambda \theta_f$ with $(\mathcal{I} - \gamma\mathcal{P}^\pi)^{-1}(f' \circ \zeta) = \langle \phi, \theta_f \rangle$ and dual nonnegativity $0 \le \langle \mu^\pi, \omega_d \rangle$ on $\Omega$.

---

### 3. Hoeffding, Two-Sided Bernstein, and Fast-Rate OLS Constants (Lemmas 16–18, `sections/A5-technical.tex:43, 51, 102`; `sections/A4-analysis.tex:104`)
* **Discrepancy**:
  1. Lemma 16 (`sections/A5-technical.tex:43`) and `sections/A4-analysis.tex:104` state two-sided Hoeffding with $\log(1 / (2\delta))$ instead of $\log(2 / \delta)$.
  2. Lemma 17 (`sections/A5-technical.tex:51`) states the two-sided $\pm$ bound with $\log(1 / \delta)$ instead of $\log(2 / \delta)$ (one-sided holds with $\log(1 / \delta)$).
  3. The proof of Lemma 18 (`sections/A5-technical.tex:102`) bounds $Z_i(f) \in [-(b-a), b-a]$ rather than $[-(b-a)^2, (b-a)^2]$ for squared-loss differences $(f(X_i) - Y_i)^2 - (f^\star(X_i) - Y_i)^2$, giving quadratic dependence $(b - a)^2$ and $(b - a)$ in $C_{\mathrm{reg}}$ (sharp repaired constant $C_{\mathrm{reg}}(a, b) = 8(b - a)^2 + \frac{4}{3}(b - a)$).
* **Counterexamples**:
  * `Papers.arxiv_2410_17538.hoeffding_wrong_log_counterexample` (`Counterexamples.lean`) for $N = 1$ symmetric Rademacher variable at $\delta = 2/5$ (where $\log(1/(2\delta)) = \log(5/4) > 0$).
  * `Papers.arxiv_2410_17538.bernstein_two_sided_wrong_log_counterexample` (`Counterexamples.lean`) for $N = 1$ symmetric Rademacher variable at $\delta = 9/10$.
* **Repair**: `TechnicalLemmas.lean` proves `hoeffding_concentration` ($\log(2/\delta)$), `bernstein_concentration_upper`/`_lower` ($\log(1/\delta)$), `bernstein_concentration_two_sided` ($\log(2/\delta)$), and `pac_regression_fast_rate` with `cRegOLS a b = 8 * (b - a)^2 + (4 / 3) * (b - a)`.

---

### 4. Continuous-Measure Density Scaling in OLS & NCE Regularity (Theorems 6 and 8, `sections/A3-RepLearn.tex:60-64, 82, 224`)
* **Discrepancy**: On general $\sigma$-finite reference measures $\nu_S \otimes \nu_A$ where densities need not be $\le 1$ (unlike normalized discrete `Measure.count`), `HasOLSRegularity` ($P^\pi \ge 1/C_P$, $d^{\pi_b}(sa)/d^{\pi_b}(sa') \le C_{\mathrm{cov}}$) and `HasNCERegularity` ($d^{\pi_b} \ge 1/C_d$) do not imply $f^\star \le \sqrt{C_{\mathrm{cov}}}$, $d^{\pi_b}/P^\pi \le C_P$, or $P^\pi/d^{\pi_b} \le C_d$ without pointwise bounds $d^{\pi_b} \le 1$ and $\hat{P}^\pi \le 1$. (Additionally, `sections/A3-RepLearn.tex:80` contains the typographical slip $\int Q^\pi(s', a', s', a') = 1$ for $\int Q^\pi(s', a', s, a) = 1$.)
* **Counterexample**: `Papers.arxiv_2410_17538.continuous_density_scaling_counterexample` (`Counterexamples.lean`) constructs a discounted rank-2 ($d = 2$) MDP on $S = [0, 1/4]$ with Lebesgue measure satisfying all standing assumptions (low-rank MDP, Assumptions 1–3, `HasOLSRegularity` with $C_P = 1/2$, $C_{\mathrm{cov}} = 5/3$, and `HasNCERegularity` with $C_d = 1$) where both $f^\star(sa_0, sa_0) > \sqrt{C_{\mathrm{cov}}}$ and $P^\pi(sa_0 \mid sa_0) / d^{\pi_b}(sa_0) > C_d$.
* **Repair**: `RepLearn.lean` includes explicit $d^{\pi_b} \le 1$ and $\hat{P}^\pi \le 1$ bounds on general $\sigma$-finite reference measures (`ols_learning_error_regression`, `ols_contrastive_learning_error`, `nce_learning_error`), and discharges them automatically on discrete `Measure.count` (`ols_learning_error_regression_count`, `nce_learning_error_count`).

---

### 5. Dual Nonnegativity & Candidate-Kernel Saddle Realizability in Dataset Error (Lemma 11, `sections/A4-analysis.tex:67-95`, Remark 1)
* **Discrepancy**: In Lemma 11 (`sections/A4-analysis.tex:67-95`) and Remark 1 (`sections/03-algorithm.tex`), the dual domain is written $|\langle \hat{\mu}^\pi, \omega_d \rangle| \le C_\infty^\pi$ or $0 \le \langle \hat{\mu}^\pi, \omega_d \rangle \le 1$, and the proof treats $\bar{\rho} = \min_{\theta_Q \in \Theta}\max_{\omega_d \in \Omega} \mathcal{L}(\theta_Q, \omega_d)$ as a saddle point without requiring candidate-kernel saddle realizability (`IsCandidateSaddle`) and dual nonnegativity $0 \le \langle \hat{\mu}^\pi, \omega_d \rangle \le C_\infty^\pi$. Without `IsCandidateSaddle`, even when $\hat{P}^\pi = P^\pi$ ($\xi = 0$), $\bar{\rho}$ need not equal $\rho_{\hat{P}}(\pi)$.
* **Counterexample**: `Papers.arxiv_2410_17538.dataset_error_missing_saddle_counterexample` (`Counterexamples.lean`) exhibits a 2-state, 1-action, $d = 3$ MDP satisfying all standing assumptions (low-rank MDP, Assumptions 1–3 with $\mathcal{F} = \{\mathrm{rep}^\star, \widehat{\mathrm{rep}}\}$ and $C_\infty^\pi = 1$) where the candidate $\widehat{\mathrm{rep}} \in \mathcal{F}$ satisfies $\hat{P}^\pi = P^\pi$ ($\xi = 0$) yet $|\bar{\rho} - \rho_{\hat{P}}(\pi)| = 1/4$ on the finite-supremum unconstrained domain and $1/2$ on Remark 1's domain $\Theta(\hat{\phi}) \times \Omega_+(\hat{\mu}^\pi)$.
* **Repair**: `ErrorDecomposition.lean` defines `diceDualDomain μPi Cpi` with explicit $0 \le \langle \mu^\pi(sa), \omega_d \rangle \le C_\infty^\pi$ and `IsCandidateSaddle`, proves `isCandidateSaddle_true_kernel` for the true representation, and proves `complexity_dataset_error_sa` and `complexity_dataset_error`.

---

### 6. Uniform Convergence over $(\theta_Q, \omega_d)$ and Candidate Family $\mathcal{F}$ (Lemma 12, `sections/A4-analysis.tex:101-127`)
* **Discrepancy**: Lemma 12 (`sections/A4-analysis.tex:101-127`) applies Hoeffding at a single parameter point $(\theta_Q, \omega_d)$ without a union bound or $\varepsilon$-net covering argument over the minimax domain $\Theta \times \Omega$ and the learned representation family $\mathcal{F}$. Furthermore, the single-sample difference has range $[-1 - C_\infty^\pi/(1-\gamma), 1 + C_\infty^\pi/(1-\gamma)]$ (oscillation $\le 2 C_\infty^\pi / (1 - \gamma)$ on the transition term) rather than $\tilde{O}((1-\gamma)^{-1})$ without $C_\infty^\pi$ or covering-number factors $\log|\mathcal{F}| + d\log N$.
* **Counterexample**: `Papers.arxiv_2410_17538.statistical_error_missing_uniform_convergence_counterexample` (`Counterexamples.lean`) constructs a 200-state, 1-action, $d = 200$ uniform MDP satisfying all standing assumptions (low-rank MDP, Assumptions 1–3 with $C_\infty^\pi = 1$, $|\mathcal{F}| = 1$), $N = 3$, $\delta = 1/2$, $\bar{\rho} = \rho_P(\pi) = 1$, where the empirical minimax estimator satisfies $|\hat{\rho} - \bar{\rho}| \ge 397/400$ with probability $\ge 191/200 > 1/2 = \delta$, refuting the non-uniform Hoeffding bound.
* **Repair**: `StatisticalError.lean` proves `complexity_statistical_error_finite` (for finite grids $\Theta_0 \times \Omega_0$) and `complexity_statistical_error_uniform_family`, `complexity_statistical_error_closedBall`, and `complexity_statistical_error_uniform_family_fullEmpirical` (combining `TauCeti` $\ell_2$-ball covering numbers and union bounds over $\mathcal{F}$).

---

### 7. Contrastive OLS Objective vs. Fast-Rate $O(1/N)$ Excess Risk Bound (Theorem 6, `sections/A3-RepLearn.tex:31, 55-73`)
* **Discrepancy**: Section 3 (`sections/03-algorithm.tex`) and Appendix A.3 (`sections/A3-RepLearn.tex:31`) define the contrastive OLS objective using empirical positive expectations on $d^{\pi_b} \otimes P^\pi$ and squared expectations on independent pairs from $d^{\pi_b} \times d^{\pi_b}$, without pointwise paired regression targets $f^\star(x_i, x_i')$. While the proof of Theorem 6 (Appendix A.3, `sections/A3-RepLearn.tex:71-73`) invokes the fast-rate $O(1/N)$ excess-risk bound (Lemma 18), contrastive OLS ERM cannot attain the fast $O(1/N)$ $L^2$ / $O(N^{-1/2})$ $L^1$ rate without paired targets, instead achieving the Hoeffding $O(N^{-1/2})$ $L^2$ / $O(N^{-1/4})$ $L^1$ rate.
* **Counterexample**: `Papers.arxiv_2410_17538.contrastive_ols_fast_rate_counterexample` (`Counterexamples.lean`) exhibits a 400-state, 1-action, $d = 400$ MDP with $|\mathcal{F}| = 2$, $N = 1$, $\delta = 1/2$ satisfying all standing assumptions (low-rank MDP, Assumptions 1–3, `HasOLSRegularity` with $C_P = 532$, $C_{\mathrm{cov}} = 1$, $d^{\pi_b} \le 1$, $P^\star \le 1$), where contrastive OLS ERM selects the wrong candidate with excess $L^2$ error $> 9801/400$ with probability $\ge 1197/1600 > 1/2 = \delta$.
* **Repair**: `RepLearn.lean` and `SampleComplexity.lean` formalize both the true $O(N^{-1/4})$ $L^1$ / $O(N^{-1/2})$ $L^2$ bound for the contrastive OLS objective (`ols_contrastive_learning_error`, `spectralDICE_ols_sample_complexity_contrastive`) and the fast-rate $O(N^{-1/2})$ $L^1$ bound when paired regression targets are available (`ols_learning_error_regression`, `ols_learning_error_regression_count`, `spectralDICE_ols_sample_complexity_regression`, `spectralDICE_ols_sample_complexity_count`).
