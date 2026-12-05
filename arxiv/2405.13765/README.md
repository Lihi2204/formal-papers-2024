# Stability of Gradient Descent with Second-Order Dynamics for Time-Varying Cost Functions (`arXiv:2405.13765v1`)

## Formalization Notes

The notes below record the mathematical statement discrepancies and clarifying hypotheses identified while formalizing the compiled source `main.tex` (`arXiv:2405.13765v1`), together with their explicit Lean 4 counterexamples in [Counterexamples.lean](Papers/arxiv_2405_13765/Counterexamples.lean) and their amended theorem statements.

### 1. Theorem 1 (Section 2.2, line 333): Next-Iterate Index `x_{t+1}` vs. `x_t`

- **Source statement (`arXiv:2405.13765v1`, `main.tex` line 333)**: Theorem 1 concludes that $\lim_{t \to \infty} [f_t(x_{t+1}) - f_t(x^*)] = 0$, whereas the proof on line 380 establishes $\lim_{t \to \infty} [f_t(x_t) - f_t(x^*)] = 0$ (as also stated in Proposition 1, line 217, and Corollary 1.1, line 408).
- **Note**: Because $f_t$ varies explicitly with $t$, evaluating $f_t$ at the next step's extrapolated state $x_{t+1} = \beta_{t+1} z_{t+1} + (1 - \beta_{t+1}) y_{t+1}$ need not vanish as $t \to \infty$ even when $W_t \in \ell_\infty$ and $f_t(x_t) - f_t(x^*) = 0$ for all $t$.
- **Counterexample (`Papers.arxiv_2405_13765.thm2_next_iterate_counterexample`)**: On $E = \mathbb{R}$ with common minimizer $x^* = 0$, $\varepsilon = 1/2$, $\lambda_t = 0$, $N_t = 1$, and period-2 parameters
  $$f_{2k}(x) = \tfrac{1}{2} x^2\ (L_{2k} = 1),\quad f_{2k+1}(x) = 0\ (L_{2k+1} = 0),$$
  $$(\xi_{2k}, \beta_{2k}, \gamma_{2k}, \mu_{2k}) = (16, -3, \tfrac{1}{4}, \tfrac{1}{2}),\quad (\xi_{2k+1}, \beta_{2k+1}, \gamma_{2k+1}, \mu_{2k+1}) = (1, \tfrac{3}{4}, \tfrac{1}{2}, \tfrac{17}{32}),$$
  initialized at $(y_0, z_0) = (3, 4)$, all standing assumptions and quadratic conditions ($c_5 < 0$ and $c_7 - c_6^2 / (4 c_5) = 0 \le 0$) hold with $W_t = 32$ and $f_t(x_t) - f_t(0) = 0$ for every $t \in \mathbb{N}$, yet $(y_{2k}, z_{2k}, x_{2k}) = (3, 4, 0)$ and $(y_{2k+1}, z_{2k+1}, x_{2k+1}) = (0, 4, 3)$, so $f_{2k}(x_{2k+1}) - f_{2k}(0) = 9/2$ for all $k \in \mathbb{N}$.
- **Formalization**: Formalized in `thm2_convergent` and `thm2` ([ConvexStability.lean](Papers/arxiv_2405_13765/ConvexStability.lean)) with conclusion `Filter.Tendsto (fun t ↦ f t (x t) - f t xStar) Filter.atTop (𝓝 0)`.

### 2. Theorem 1 and Corollary 1.1 (Section 2.2, lines 314–328 and 401–410): Missing Positive Lower Bound on `γ_t`, `β_t = 1` Division, and Uniform Upper Bound `γ_t ≤ γBar < 3/2`

- **Source statement (`arXiv:2405.13765v1`, `main.tex` lines 314–328)**: Theorem 1 requires $\lambda_t \in [0, 1 - \varepsilon]$ and $\xi_t \in [\varepsilon, \infty)$ with $\varepsilon > 0$, plus $c_5 < 0$ and $c_7 - c_6^2 / (4 c_5) \le 0$, without imposing a uniform positive lower bound $\gamma_t \ge \underline{\gamma} > 0$.
- **Note**: While $c_5 < 0$ implies $\gamma_t > 0$ pointwise (`thm2C5_neg_imp_gamma_pos`), $\gamma_t$ can decay summably to $0$, preserving $W_t \in \ell_\infty$ (`thm2_bounded`) while preventing $f_t(x_t) - f_t(x^*) \to 0$. In addition, at $\beta_t = 1$ ($\bar{\beta}_t = 0$, which occurs at the left endpoint $\gamma_t = 1$ of Corollary 1.1), the formula $c_7 = \xi_{t+1} - \xi_t \bar{\beta}_t^{-2}$ divides by zero.
- **Counterexample (`Papers.arxiv_2405_13765.thm2_vanishing_gamma_counterexample`)**: On $E = \mathbb{R}$ with $f_t(x) = \tfrac{1}{2}(x - 1)^2$ ($x^* = 1$, $L_t = N_t = 1$), $\varepsilon = 1/2$, $\lambda_t = 0$, $\xi_t = 1/2$, $\beta_t = 1/2$, $\gamma_t = \mu_t = 1 / (4 \cdot 2^t)$, and $y_0 = z_0 = 0$, all hypotheses of Theorem 1 hold and $W_t$ is bounded above, yet $x_t \le 1/2$ and $f_t(x_t) - f_t(1) \ge 1/8$ for all $t \in \mathbb{N}$.
- **Formalization**: Boundedness (`thm2_bounded` / `thm2_bounded_cleared`) holds without a uniform lower bound on $\gamma_t$, while convergence (`thm2_convergent` / `thm2_convergent_cleared` / `thm2`) includes the explicit hypothesis `(hγMin : 0 < γMin) (hγ : ∀ t : ℕ, γMin ≤ γ t)`. Clearing denominators via `thm2D7 ξ β t := ξ (t + 1) * (1 - β t) ^ 2 - ξ t` (`thm2QuadCondCleared`) is equivalent to `thm2QuadCond` whenever $\beta_t \neq 1$ (`thm2QuadCond_iff_of_beta_ne_one`) and remains well-defined at $\beta_t = 1$.
- **Corollary 1.1 uniform upper bound**: In Corollary 1.1 (`cor1_convergent`), asymptotic convergence requires $\lambda_t \le 1 - \varepsilon$ with $\varepsilon > 0$ uniformly in $t$, so we formalize the uniform upper bound $\gamma_t \le \bar{\gamma} < 3/2$ (`γ t ∈ Set.Icc 1 γBar` with `γBar < 3 / 2`) rather than a pointwise strict inequality $\gamma_t < 3/2$.

### 3. Proposition 2 (Section 2.3, lines 428–444): Lyapunov Inequality vs. Equality and Positive Lower Bounds on `β_t` and `σ_t`

- **Source statement (`arXiv:2405.13765v1`, `main.tex` lines 428–444)**:
  1. Equation (20) (line 431) and proof line 444 write $V_{t+1} = (1 - \omega_t) V_t$, whereas Equations (22a)–(27) derive the inequality $V_{t+1} \le (1 - \omega_t) V_t$.
  2. Proposition 2 allows $\beta_t \in [0, 1]$ (including $\beta_t = 0$) and Definition 3 (strong convexity, line 161) allows $\sigma_t \ge 0$ (including $\sigma_t = 0$), both of which yield $\omega_t = 0$ in Equation (21a) and prevent exponential convergence to zero.
  3. In Equations (22b)–(24), expressing $(1 - \bar{\beta}_t^{-2}) \|x_t - z_t\|^2$ directly as $(\bar{\beta}_t^2 - 1) \|y_t - z_t\|^2$ avoids dividing by $\bar{\beta}_t = 1 - \beta_t$ when $\beta_t = 1$.
- **Counterexamples**:
  - `Papers.arxiv_2405_13765.prop2_equality_counterexample`: On $E = \mathbb{R}$ with $f_t(x) = \tfrac{1}{2} x^2$ ($\sigma_t = L_t = N_t = 1$), $\beta_t = \mu_t = \nu_t = \varepsilon = 1/2$, $\gamma_t = 1/4$, and $(y_0, z_0) = (2, 0)$, one obtains $V_0 = 4$, $\omega_0 = 3/14$, and $V_1 = 5/8 \neq 22/7 = (1 - \omega_0) V_0$.
  - `Papers.arxiv_2405_13765.prop2_zero_beta_counterexample`: With the same cost and $\beta_t = 0$, $\mu_t = 1$, $\gamma_t = \nu_t = 1/2$, $(y_0, z_0) = (0, 10)$, every step satisfies $x_t = 0$ and $V_t = 200 \not\to 0$.
  - `Papers.arxiv_2405_13765.prop2_zero_sigma_counterexample`: With $f_t \equiv 0$ ($\sigma_t = L_t = 0$), $N_t = 1$, $\beta_t = \mu_t = \nu_t = 1/2$, $\gamma_t = 1/4$, and $y_0 = z_0 = 10\sqrt{2}$, every step satisfies $V_t = 200 \not\to 0$.
- **Formalization**: Formalized in `prop2_lyap_step_le_at`, `prop2_omega_lower_bound`, `prop2_exp_decay`, and `prop2` ([StrongConvexStability.lean](Papers/arxiv_2405_13765/StrongConvexStability.lean)) with the one-step inequality $V_{t+1} \le (1 - \omega_t) V_t$ and explicit uniform lower bounds `0 < βMin ≤ β t` and `0 < σMin ≤ σ t`.

### 4. Theorem 2 (Section 2.4, Time-Varying Optimal Points)

- Theorem 2 (`thm3_prop1`, `thm3_thm2_convergent`, `thm3_prop2` in [TimeVaryingStability.lean](Papers/arxiv_2405_13765/TimeVaryingStability.lean)) inherits the repaired regime hypotheses from Sections 2.1–2.3: `0 < normP t` across all regimes, `0 < γMin ≤ γ t` and `thm2QuadCondCleared` in the weighted smooth convex regime, and `0 < σMin ≤ σ t` and `0 < βMin ≤ β t` in the strongly convex regime.

### Formalization Notes on Routine Conventions and Experimental Parameters

- **Normalization positivity**: Because $\alpha_t = \mu_t / N_t$ and $\eta_t = \gamma_t / N_t$ divide by $N_t$, theorems using step sizes make $0 < N_t$ explicit alongside $L_t \le N_t$.
- **Strict strong convexity in Appendix A Lemma A.7**: Definition 3 allows $\sigma \ge 0$, whereas the upper bound $f(x) - f(x^*) \le \frac{1}{2\sigma} \|\nabla f(x)\|^2$ in Appendix A Lemma A.7 divides by $\sigma$ (and fails at $\sigma = 0$); `strongConvex_dist_min` ([Preliminaries.lean](Papers/arxiv_2405_13765/Preliminaries.lean)) makes `0 < σ` explicit.
- **Objective value boundedness**: Under Assumptions 1–3, suboptimality $f_t(x_t) - f_t(x_t^*)$ is uniformly bounded; uniform boundedness of $|f_t(x_t)|$ itself additionally requires $|f_t(x_t^*)|$ to be uniformly bounded (since adding a time-varying constant to $f_t$ preserves Assumptions 1–3).
- **Example 1 minimizer uniqueness**: In Section 4 Example 1, uniqueness of the common minimizer $x^* = [1, 1]^\top$ holds for every switch time $\tau > 0$ (at $\tau = 0$, $D_t = [0, 1]^\top$ for all $t$, so $[x_1, 1]^\top$ minimizes every $f_t$); `ex1_unique_commonMinimizer` ([Examples.lean](Papers/arxiv_2405_13765/Examples.lean)) states the sharp hypothesis `0 < τ`.
- **Log-cosh positivity and Appendix B vs. Figures 1–2 captions**: In Section 3 Equation (31), $a_t > 0$ is tacitly assumed so that the logarithm argument is strictly positive (`0 < a t` is explicit in the log-cosh lemmas). Figure 1's caption (line 414) mentions $a_t = 1$ and $t > 50$ whereas Appendix B.1 (lines 857–859) specifies $a_t = 5$ and $t \ge 50$; similarly, Figure 2's caption (line 640) describes changing $b_t$ from $7$ to $14$ at $t = 50$ whereas Appendix B.2 (lines 867–870) specifies $b_t = 7$ ($N_t = 49$) for $t < 50$ and $b_t = 21$ ($N_t = 441$) for $t \ge 50$. Our general log-cosh smoothness theorem `logCoshCost_hasLipschitzGrad` establishes $L_t = b_t^2$ for arbitrary parameters, and `appExp_fig1_fig3_witness` and `appExp_fig2_witness` instantiate the Appendix B schedules.

## Source & Attribution

- **Title**: *On the stability of gradient descent with second order dynamics for time-varying cost functions*
- **Authors**: Travis E. Gibson, Sawal Acharya, Anjali Parashar, Joseph E. Gaudio, and Anuradha M. Annaswamy
- **Copyright**: Copyright © 2024–2025 the author(s), retained under the Creative Commons Attribution 4.0 International License (no separate copyright notice appears in the compiled preprint source).
- **Source**: [arXiv:2405.13765](https://arxiv.org/abs/2405.13765) (formalized version: `arXiv:2405.13765v1`; published in *Transactions on Machine Learning Research*, 2025).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL <https://creativecommons.org/licenses/by/4.0/>, full legal text at <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2405_13765.lean`, all files under `Papers/arxiv_2405_13765/`, and `README.md`) is an AI-generated mathematical formalization adapted from `arXiv:2405.13765v1`. Mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, examples, and counterexamples have been translated into Lean 4, with repaired hypotheses and conclusions documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, assumptions, propositions, theorems, corollaries, examples, and technical appendix results in `main.tex` (`arXiv:2405.13765v1`), formalized on arbitrary real inner product spaces (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`, specialized to `EuclideanSpace ℝ (Fin 2)` and `ℝ` in concrete examples and counterexamples) and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Exact scope and repairs**: Proposition 1, Corollary 1.1, Example 1, Appendix A, and Appendix B are formalized in full generality. Theorem 1 (Section 2.2) and Proposition 2 (Section 2.3) are formalized in amended form addressing three mathematical discrepancies in `arXiv:2405.13765v1` (next-iterate index `x_{t+1}` vs. `x_t` and missing lower bound `γ_t ≥ γ_min > 0` in Theorem 1; equality `V_{t+1} = (1 - ω_t) V_t` vs. `≤` and missing positive lower bounds `β_t ≥ β_min > 0`, `σ_t ≥ σ_min > 0` in Proposition 2), alongside explicit Lean 4 counterexamples on `ℝ` for each un-amended statement in [Counterexamples.lean](Papers/arxiv_2405_13765/Counterexamples.lean). Numerical floating-point plots (Figures 1–3) are outside formal scope, while the underlying analytical cost functions, smoothness bounds, and hyperparameter schedules from Section 3 and Appendix B are formally proved.

## Section-to-Module Mapping

| Source Section / Statement (`arXiv:2405.13765v1`) | Mathematical Content | Lean 4 Module | Key Declarations (`Papers.arxiv_2405_13765.*`) |
|:--- |:--- |:--- |:--- |
| §2 (Equations (1)–(2)) | Discrete High-Order Tuner dynamics & constructive trajectories | [Preliminaries.lean](Papers/arxiv_2405_13765/Preliminaries.lean) | `IsHighOrderTuner`, `htPair`, `htY`, `htZ`, `htX`, `isHighOrderTuner_ht` |
| §2 (Definitions 1–3, Assumptions 1–3) | Convexity, `L`-smoothness, `σ`-strong convexity, Assumptions 1–3 | [Preliminaries.lean](Papers/arxiv_2405_13765/Preliminaries.lean) | `strongConvexOn_iff_forall_add_inner_add_half_le`, `IsSmoothConvexBounded`, `HasCommonMinimizer`, `IsSmoothnessUpperBound` |
| Appendix A (Lemmas A.1–A.9, Corollary A.8.1) | First-order, cocoercivity, distance-to-minimizer, and Bubeck inequalities | [Preliminaries.lean](Papers/arxiv_2405_13765/Preliminaries.lean) | `convexOn_first_order_condition`, `hasLipschitzGrad_iff_quad_upper_bound`, `strongConvexOn_grad_mono`, `smoothConvex_cocoercive`, `strongSmooth_cocoercive`, `smoothConvex_dist_min`, `strongConvex_dist_min`, `bubeck_smooth_convex_ineq`, `bubeck_minimizer_ineq`, `bubeck_lambda_ineq`, `bubeck_lambda_normP_ineq` |
| §2.1–2.3 (Equations (4), (13)–(21)) | Lyapunov functions `V_t`, `W_t` and unified one-step expansion | [Preliminaries.lean](Papers/arxiv_2405_13765/Preliminaries.lean) | `lyapV`, `lyapW`, `thm2C5`, `thm2C6`, `thm2C7`, `thm2D7`, `thm2QuadCond`, `prop2Rho`, `prop2Omega`, `lyapW_succ_sub_lyapW_le` |
| §2.1 (Proposition 1) | Direct Lyapunov monotonicity, boundedness, and suboptimality convergence | [ConvexStability.lean](Papers/arxiv_2405_13765/ConvexStability.lean) | `prop1_lyap_step_le_at`, `prop1_lyap_antitone`, `prop1_signals_bounded`, `prop1_tendsto`, `prop1` |
| §2.2 (Theorem 1, repaired) | Weighted Lyapunov stability and suboptimality convergence | [ConvexStability.lean](Papers/arxiv_2405_13765/ConvexStability.lean) | `thm2QuadCondCleared`, `thm2_bounded`, `thm2_bounded_cleared`, `thm2_convergent`, `thm2_convergent_cleared`, `thm2` |
| §2.2 (Corollary 1.1) | Explicit hyperparameter family `γ_t ∈ [1, 1.5]`, `μ_t = 1`, `β_t = 1 / γ_t` | [ConvexStability.lean](Papers/arxiv_2405_13765/ConvexStability.lean) | `cor1_quadCondCleared_bounded`, `cor1_bounded`, `cor1_quadCondCleared_convergent`, `cor1_quadCond_convergent`, `cor1_convergent` |
| §2.3 (Proposition 2, repaired) | Single-step contraction and exponential convergence under strong convexity | [StrongConvexStability.lean](Papers/arxiv_2405_13765/StrongConvexStability.lean) | `prop2_omega_lower_bound`, `prop2_lyap_step_le_at`, `prop2_exp_decay`, `prop2_signals_bounded`, `prop2` |
| §2.4 (Theorem 2) | Piecewise-constant minimizers with finitely many changes across all regimes | [TimeVaryingStability.lean](Papers/arxiv_2405_13765/TimeVaryingStability.lean) | `HasFiniteChanges`, `thm3_window_lyap_prop1`, `thm3_window_lyap_thm2`, `thm3_window_lyap_prop2`, `thm3_prop1`, `thm3_thm2`, `thm3_thm2_convergent`, `thm3_prop2` |
| §4 (Example 1) | 2D streaming regression example and delayed convergence onset | [Examples.lean](Papers/arxiv_2405_13765/Examples.lean) | `ex1Data`, `ex1Cost`, `ex1Grad`, `ex1Minimizer`, `ex1_unique_commonMinimizer`, `ex1_delay_at_switch`, `ex1_cor1_convergent` |
| §3 & Appendix B (Equation (31), Appendix B) | Experimental log-cosh potentials, `b_t^2`-smoothness, and 2D witnesses | [Examples.lean](Papers/arxiv_2405_13765/Examples.lean) | `logCoshCost`, `logCoshGrad`, `logCoshCost_convexOn`, `logCoshCost_hasLipschitzGrad`, `logCoshCost_isMinOn`, `appExp_fig2_witness`, `appExp_fig1_fig3_witness`, `prop2_euclidean2_witness` |
| §2.2 & §2.3 | Formal counterexamples on `ℝ` for compiled source discrepancies | [Counterexamples.lean](Papers/arxiv_2405_13765/Counterexamples.lean) | `thm2_next_iterate_counterexample`, `thm2_vanishing_gamma_counterexample`, `prop2_equality_counterexample`, `prop2_zero_beta_counterexample`, `prop2_zero_sigma_counterexample` |
