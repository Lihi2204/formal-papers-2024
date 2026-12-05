# Mini-batch Stochastic Subgradient for Functional Constrained Optimization (`arXiv:2401.10616v1`)

Lean 4 formalization of `arXiv:2401.10616v1` (*Mini-batch stochastic subgradient for functional constrained optimization*, Nitesh Kumar Singh, Ion Necoara, and Vyacheslav Kungurtsev; *Optimization*, 73(7), 2159–2185, 2023).

## Formalization Notes

**Source**: Nitesh Kumar Singh, Ion Necoara, and Vyacheslav Kungurtsev, *Mini-batch stochastic subgradient for functional constrained optimization*, `arXiv:2401.10616v1` (DOI: `10.1080/02331934.2023.2189015`, *Optimization*, 73(7), 2159–2185, 2023).

The notes below record four mathematical clarifications identified while formalizing the compiled LaTeX source (`minibatch_subgradient2022.tex`) in Lean 4. Each item includes the exact source location, a self-contained counterexample on Euclidean carriers satisfying all standing hypotheses (`Papers/arxiv_2401_10616/Counterexamples.lean`), and the amended theorem proved in `Papers.arxiv_2401_10616`.

---

### 1. Second-Moment Scaling in Lemma 3.4 (Eq. (13), lines 286–305)

- **Compiled statement**: Lemma 3.4 assumes Assumption 2.4 (`HasHolderianGrowth` with constant $\bar{c} > 0$ and exponent $q \ge 1$) and a nonnegative random vector $\xi = (\xi^1, \dots, \xi^m) \ge 0$ with $\min_{j=1:m} \mathbb{E}[\xi^j] > 0$, and states
  $$(d_{\mathcal{X}}(y))^{2q} \le c \, \mathbb{E}\big[(h(y, \xi))_+^2\big] \quad \forall y \in \mathcal{Y} \qquad \text{with} \qquad c = \left(\frac{\bar{c}}{\min_{j=1:m} \mathbb{E}[\xi^j]}\right).$$
- **Source of discrepancy**: In lines 297–298, the compiled proof applies Jensen's inequality first to obtain $(\max_{j=1:m}(\mathbb{E}[\xi^j] h_j(y)))_+^2$ and then factors $\min_{j=1:m} \mathbb{E}[\xi^j]$ out of the squared positive part un-squared rather than as $(\min_{j=1:m} \mathbb{E}[\xi^j])^2$. Conversely, squaring $\xi^{j^*}(h_{j^*}(y))_+ \le (h(y,\xi))_+$ prior to taking expectations gives $(\xi^{j^*})^2 (h_{j^*}(y))_+^2 \le (h(y,\xi))_+^2$, whose expectation scales with $\mathbb{E}[(\xi^j)^2]$. When $\xi$ takes values strictly between $0$ and $1$, $\mathbb{E}[(\xi^j)^2] < \mathbb{E}[\xi^j]$. For the indicator sampling vectors $\xi = e_{S'} \in \{0, 1\}^m$ in Section 3.2 (Eq. (16), lines 309–327) and Theorem 3.5 (lines 333–338), $(\xi^j)^2 = \xi^j$ holds pointwise, so both formulas agree at $c = \bar{c} m / \tau_2$.
- **Counterexample (`Papers.arxiv_2401_10616.lem3_4_un_squared_counterexample`)**: On $\mathbb{R}^1$ with $\mathcal{Y} = [-1, 1]$, $h_0(x) = x_0$, $h_1(x) = 0$ ($\mathcal{X} = [-1, 0]$), $\bar{c} = 1$, $q = 1$, and deterministic $\xi = (1/2, 1/2)$ ($\bar{\xi} = 1$), at $y = 1 \in \mathcal{Y}$ one has $(d_{\mathcal{X}}(y))^2 = 1$ whereas $(\bar{c} / \min_j \mathbb{E}[\xi^j]) \, \mathbb{E}[(h(y, \xi))_+^2] = (1 / (1/2)) \cdot (1/4) = 1/2 < 1$.
- **Formalization**: `stochConstr_holderian_growth` (`StochasticReformulation.lean`) and `stoch_holderian_growth` (`FeasibilityRecurrence.lean`) assume only $\xi \ge 0$ and $\mathbb{E}[\xi^j] > 0$ (no $\bar{\xi}$ bound) and prove Eq. (13) with the sharp second-moment constant $c = \bar{c} / \min_{j=1:m} \mathbb{E}[(\xi^j)^2]$ (which by Jensen's inequality is $\le \bar{c} / (\min_{j=1:m} \mathbb{E}[\xi^j])^2$), while `stochConstr_holderian_growth_idempotent` recovers $c = \bar{c} / \min_{j=1:m} \mathbb{E}[\xi^j]$ whenever $(\xi^j)^2 = \xi^j$.

---

### 2. Right Endpoint at $\mathcal{L} > 1$ in Eq. (24) (lines 534–541)

- **Compiled statement**: Eq. (24) (lines 534–541) states for $\mathcal{L} \ge 0$:
  $$0 < \alpha_k \le \alpha_k(2 - \alpha_k \mathcal{L}) < 1 \iff \alpha_k \in \begin{cases} \left(0, \frac{1}{2}\right) & \text{if } \mathcal{L} = 0, \\ \left(0, \frac{1 - \sqrt{(1 - \mathcal{L})_+}}{\mathcal{L}}\right) & \text{if } \mathcal{L} > 0. \end{cases}$$
- **Source of discrepancy**: When $\mathcal{L} > 1$, $(1 - \mathcal{L})_+ = 0$, so the right-hand open interval is $(0, 1/\mathcal{L})$. At the right endpoint $\alpha_k = 1/\mathcal{L}$, however, $\alpha_k(2 - \alpha_k\mathcal{L}) = \alpha_k = 1/\mathcal{L} < 1$, so the weak inequality $\alpha_k \le \alpha_k(2 - \alpha_k\mathcal{L}) < 1$ holds at $\alpha_k = 1/\mathcal{L}$ even though $\alpha_k \notin (0, 1/\mathcal{L})$.
- **Counterexample (`Papers.arxiv_2401_10616.eq19_weak_ineq_counterexample`)**: At $\mathcal{L} = 2$ and $\alpha_k = 1/2$, $0 < \alpha_k \le \alpha_k(2 - \alpha_k\mathcal{L}) = 1/2 < 1$ holds while $\alpha_k < (1 - \sqrt{(1 - \mathcal{L})_+})/\mathcal{L} = 1/2$ fails.
- **Formalized repairs**:
  1. `stepsize_weight_lt_one_iff` (`ConvexConvergence.lean`) proves the exact two-branch open-interval equivalence for the strict inequality $0 < \alpha_k < \alpha_k(2 - \alpha_k\mathcal{L}) < 1$ across all $\mathcal{L} \ge 0$.
  2. `stepsize_weight_le_lt_one_iff` (`ConvexConvergence.lean`) proves the exact three-branch equivalence of the weak inequality $0 < \alpha_k \le \alpha_k(2 - \alpha_k\mathcal{L}) < 1$ for all $\mathcal{L} \ge 0$: $(0, 1/2)$ when $\mathcal{L} = 0$, $(0, (1 - \sqrt{1 - \mathcal{L}})/\mathcal{L})$ when $0 < \mathcal{L} \le 1$, and $(0, 1/\mathcal{L}]$ when $1 < \mathcal{L}$.
  3. All four general Theorem 4.4 bounds (`nonstrong_convex_convergence`, `nonstrong_convex_convergence_det_v0`, `nonstrong_convex_feasibility_convergence`, and `nonstrong_convex_feasibility_unconditional`) use the full weak-inequality stepsize condition $0 < \alpha_0 \le \alpha_0(2 - \alpha_0\mathcal{L}) < 1$.

---

### 3. Sign of Infeasible Objective Gaps in Theorem 4.4 (lines 550–586)

- **Compiled statement**: Theorem 4.4 bounds the expected feasibility violation of the ergodic average $\hat{x}_k$ by
  $$\mathbb{E}\big[\mathrm{dist}^2(\hat{x}_k, \mathcal{X})\big] \le \left(\frac{1}{C_{\beta, c, \mathcal{B}_h} S_k}\right)^{1/q} \left[ \|v_0 - \bar{v}_0\|^{2/q} + \mathcal{B}^{2/q} \sum_{t=1}^k \alpha_t^{2/q} \right].$$
- **Source of discrepancy**: Summing the one-step recursion over $t = 1:k$ (lines 573–574) produces both $C_{\beta, c, \mathcal{B}_h} \sum_{t=1}^k w_t \mathbb{E}[\mathrm{dist}^{2q}(x_t, \mathcal{X})]$ and $\sum_{t=1}^k w_t \mathbb{E}[F(x_t) - F^*]$ on the left-hand side. Because $F^* = \min_{x \in \mathcal{X}} F(x)$ is the constrained minimum over $\mathcal{X} \subseteq \mathcal{Y}$ while the iterates satisfy $x_t \in \mathcal{Y}$, $F(x_t) - F^*$ can be negative on $\mathcal{Y} \setminus \mathcal{X}$, so dropping $\sum_{t=1}^k w_t \mathbb{E}[F(x_t) - F^*]$ requires bounding it from below.
- **Counterexample (`Papers.arxiv_2401_10616.thm4_4_infeasible_obj_counterexample`)**: On $\mathbb{R}^1$ with $\mathcal{Y} = [-1000, 1]$, $h_0(x) = -x_0$ ($\mathcal{X} = [0, 1]$), $f_0(x) = x_0$, $g_0(x) = 0$ ($F^* = 0$, $\mathcal{X}^* = \{0\}$, $B = 1$, $L = 0$), deterministic $(\zeta, \xi) = (1, 1)$, $\beta = 1 / 1000$, constant $\alpha_t = 2 / 5$ satisfying Eq. (24) ($w_t = 4/5 < 1$), and $x_0 = 0$, at $k = 500$ one has $\mathrm{dist}^2(\hat{x}_{500}, \mathcal{X}) \ge 1225$ whereas $(C S_{500})^{-1} (\|v_0 - \bar{v}_0\|^2 + \sum_{t=1}^{500} \alpha_t^2) < 1225$.
- **Formalized repairs**:
  1. Under the domain lower bound $\forall y \in \mathcal{Y}, F^* \le F(y)$ (which holds automatically whenever $B = 0$, proved in `objFun_ge_Fstar_of_B_zero`), the stated Theorem 4.4 feasibility bound holds verbatim (`nonstrong_convex_feasibility_convergence` in `ConvexConvergence.lean`).
  2. With zero additional assumptions on $F$, combining the constrained optimality normal-cone inequality $F(x) - F^* \ge -B \, \mathrm{dist}(x, \mathcal{X})$ (`objFun_sub_Fstar_ge_neg_B_infDist`) with Young's inequality against $C \, \mathbb{E}[\mathrm{dist}^{2q}(x_t, \mathcal{X})]$ prior to $w_t < 1$ absorption yields an unconditional sublinear feasibility bound for all $q \ge 1$ (`nonstrong_convex_feasibility_unconditional` in `ConvexMinibatchRates.lean`).

---

### 4. Hölderian Exponent $q > 1$ in Lemma 4.5 and Theorem 4.6 (lines 671–741)

- **Compiled statement**: Under Assumptions 2.1–2.4 with $\mu > 0$ and general $q \ge 1$, Lemma 4.5 states for all $k > k_0$:
  $$\mathbb{E}[\|v_k - x^*\|^2] + \gamma_k \mathbb{E}[\|x_k - x^*\|^2] + \frac{1}{6} C_{\beta, c, \mathcal{B}_h} \mathbb{E}[\mathrm{dist}^{2q}(x_k, \mathcal{X})] \le (1 - \gamma_k) \mathbb{E}[\|v_{k-1} - x^*\|^2] + \left(1 + \frac{6}{C_{\beta, c, \mathcal{B}_h}}\right) \frac{16}{\mu^2} \gamma_k^2 \mathcal{B}^2,$$
  from which Theorem 4.6 deduces $\mathbb{E}[\|\hat{x}_k - x^*\|^2] = \mathcal{O}((k + 1)^{-1})$ and $\mathbb{E}[\mathrm{dist}^2(\hat{x}_k, \mathcal{X})] = \mathcal{O}((k + 1)^{-2/q})$.
- **Source of discrepancy**: Bounding the infeasible objective-gap cross term $\alpha_k (2 - \alpha_k \mathcal{L}) \mathcal{B} \, \mathbb{E}[\mathrm{dist}(x_k, \mathcal{X})]$ by $\frac{1}{6} C \, \mathbb{E}[\mathrm{dist}^{2q}(x_k, \mathcal{X})]$ via Young's inequality with conjugate exponents $(2q, \frac{2q}{2q - 1})$ produces a residual term of order $\gamma_k^{2q / (2q - 1)}$. For linear regularity ($q = 1$), $\frac{2q}{2q - 1} = 2$ matches $\gamma_k^2$; for $q > 1$, $\frac{2q}{2q - 1} < 2$, which dominates $\gamma_k^2$ for large $k$.
- **Counterexample (`Papers.arxiv_2401_10616.lem4_5_q2_counterexample`)**: On $\mathbb{R}^1$ with $\mathcal{Y} = [-1/10, 1]$, $h_0(x) = -x_0$ ($\mathcal{X} = [0, 1]$), $f_0(x) = \frac{1}{2} x_0^2 + x_0$, $g_0(x) = 0$ ($\mu = 1$, $B = 1$, $L = 2$, $x^* = 0$, $F^* = 0$), $q = 2$, $\bar{c} = 1/100$, $\beta = 1/100$, deterministic $(\zeta, \xi) = (1, 1)$, and the switching stepsize schedule `strongStepsize 2 1` starting from $x_0 = 0 \in \mathcal{Y}$, the true `Mini-batch SSP` trajectory satisfies $v_t = -1/10$ and $x_{t+1} = -99/1000$ for all $t \le 7000$, and at $k = 7000 > k_0 = 15$ the left-hand side of Lemma 4.5 strictly exceeds the stated right-hand side.
- **Formalized repairs**:
  1. For $q = 1$, Lemma 4.5 and Theorem 4.6 hold with the exact stated rates (`strong_convex_recurrence` in `StrongConvexRecurrence.lean` and `strong_convex_convergence` in `StrongConvexConvergence.lean`).
  2. For general $q \ge 1$, retaining the exact conjugate exponent $\frac{2q}{2q - 1}$ yields non-asymptotic rates $\mathbb{E}[\|\hat{x}_k - x^*\|^2] = \mathcal{O}((k + 1)^{-1 / (2q - 1)})$ and $\mathbb{E}[\mathrm{dist}^2(\hat{x}_k, \mathcal{X})] = \mathcal{O}((k + 1)^{-2 / (2q - 1)})$, specializing to Theorem 4.6 at $q = 1$ (`strong_convex_convergence_holderian` in `StrongConvexConvergence.lean`).

## Source & Attribution

- **Title**: *Mini-batch stochastic subgradient for functional constrained optimization*
- **Author(s)**: Nitesh Kumar Singh, Ion Necoara, Vyacheslav Kungurtsev
- **Copyright**: Copyright © 2024 Nitesh Kumar Singh, Ion Necoara, Vyacheslav Kungurtsev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10616 (`arXiv:2401.10616v1`); DOI: https://doi.org/10.1080/02331934.2023.2189015; Optimization, 73(7), 2159-2185, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage & Empirical Boundary**: Every mathematical definition, standing assumption, example, lemma, theorem, mini-batch stepsize specialization, and optimization reduction across Sections 2–5 of `arXiv:2401.10616v1` is formalized on canonical Euclidean, convex-analytic, proximal, and product-measure carriers. In Section 5, the general constrained Lasso / second-order cone program (Eq. (28)) and robust sparse SVM reduction are formalized together with an end-to-end multi-element mini-batch convergence instantiation (`N = 4, m = 4, τ₁ = 2, τ₂ = 2`), whereas the empirical Matlab solver timings (`Table 1`) and plotted simulation trajectories (`Figure 1`) are numerical benchmark artifacts outside theorem scope.
- **Statement Clarifications**: Four mathematical clarifications for Lemma 3.4, the quadratic stepsize equivalence Eq. (24), the Theorem 4.4 feasibility estimate, and Lemma 4.5 / Theorem 4.6 for $q > 1$ are documented with explicit 1D counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2401_10616/Defs.lean` | Composite constrained problem (1), Assumptions 2.1–2.4, stochastic reformulation (8), partition and $\tau$-nice subset samplings, Algorithm 1 (`Mini-batch SSP`) trajectory on `Measure.infinitePi`, and convex / strong-convex ergodic averages |
| `Papers/arxiv_2401_10616/StochasticReformulation.lean` | Examples 1–2 (Lipschitz and $L_i$-smooth instances of Assumption 2.1), Lemma 3.1, Lemma 3.2 & Eq. (10), strong-convexity preservation, Lemma 3.3, Lemma 3.4, and Theorem 3.5 |
| `Papers/arxiv_2401_10616/ProximalDescent.lean` | Stochastic problem constants, Polyak hyperplane projection identity ($\beta = 1$), and Lemma 4.1 (`spg_basic_descent`) |
| `Papers/arxiv_2401_10616/FeasibilityRecurrence.lean` | Lemma 4.2 (`feasibility_step_contraction`), feasible-distance monotonicity & Eq. (22) (`dist_sq_rpow_iter_le_prev`), stochastic Hölderian growth, and Lemma 4.3 (`iter_opt_dist_recurrence`) |
| `Papers/arxiv_2401_10616/ConvexConvergence.lean` | Quadratic stepsize characterizations Eq. (24) (`stepsize_weight_lt_one_iff`, `stepsize_weight_le_lt_one_iff`) and Theorem 4.4 (`nonstrong_convex_convergence`, `nonstrong_convex_convergence_det_v0`, `nonstrong_convex_feasibility_convergence`) |
| `Papers/arxiv_2401_10616/ConvexMinibatchRates.lean` | Normal-cone lower bound $F(x) - F^* \ge -B \, \mathrm{dist}(x, \mathcal{X})$, unconditional Theorem 4.4 feasibility bound (`nonstrong_convex_feasibility_unconditional`), polynomial stepsize schedule, Eq. (25), Case 1, Case 2, mini-batch $(\tau_1, \tau_2)$ scaling, and $B = 0$ interpolation rates |
| `Papers/arxiv_2401_10616/StrongConvexRecurrence.lean` | Switching stepsize rule (`strongGamma`, `strongStepsize`, `strongStepsize_eq_min`), uniqueness of the optimal point (`strong_convex_unique_minimizer`), and Lemma 4.5 (`strong_convex_recurrence`) |
| `Papers/arxiv_2401_10616/StrongConvexConvergence.lean` | Cubic weight-sum bound (`strongErgodicWeightSum_ge`), Theorem 4.6 (`strong_convex_convergence`), general-$q \ge 1$ Hölderian convergence (`strong_convex_convergence_holderian`), and $\beta = 1$ mini-batch specializations (`strong_convex_minibatch_specialization`, `strong_convex_minibatch_large_c`) |
| `Papers/arxiv_2401_10616/Counterexamples.lean` | Verified 1D counterexamples (`lem3_4_un_squared_counterexample`, `eq19_weak_ineq_counterexample`, `thm4_4_infeasible_obj_counterexample`, `lem4_5_q2_counterexample`) and 2D constrained Lasso witness (`constrained_lasso_joint_witness`) |
| `Papers/arxiv_2401_10616/ConstrainedLasso.lean` | Section 5 Eq. (28) general constrained Lasso / SOCP model (`constrained_lasso_modeling_equiv`), robust sparse SVM reduction (`robust_sparse_svm_reduction`), and end-to-end $(N=4, m=4, \tau_1=2, \tau_2=2)$ mini-batch convergence instantiation (`constrained_lasso_minibatch_convergence`) |

## Main Source-to-Lean Correspondence

| Paper Item (`arXiv:2401.10616v1`) | Lean Declaration(s) in `Papers.arxiv_2401_10616` |
|:--- |:--- |
| Problem (1), $\mathcal{X}$, $\mathcal{X}^*$ | `objFun`, `maxConstr`, `feasibleSet`, `IsOptimalSol`, `optimalSet` |
| Assumptions 2.1–2.4 | `HasBoundedObjGrad`, `HasStrongConvexSubgradOn`, `HasBoundedConstrSubgrad`, `HasHolderianGrowth` |
| Section 2 Examples 1 & 2 | `example1_lipschitz_satisfies_boundedObjGrad`, `example2_smooth_satisfies_boundedObjGrad`, `example2_smooth_satisfies_boundedObjGrad_sSup` |
| Stochastic reformulation (8) & Lemma 3.1 | `stochComponent`, `stochObj`, `stochConstr`, `IsUnbiasedObjSample`, `IsPositiveConstrSample`, `stochastic_reformulation_equiv` |
| Lemma 3.2, Eq. (10) & Assumption 2.2 preservation | `stochObj_bounded_grad`, `optPoint_grad_norm_sq_le`, `optPoint_grad_norm_le`, `stochObj_expectation_strongConvex` |
| Lemma 3.3 & Lemma 3.4 | `stochConstr_bounded_subgrad`, `stochConstr_holderian_growth`, `stochConstr_holderian_growth_idempotent` |
| Subset samplings & Theorem 3.5 | `partitionSamplingMeasure`, `niceSamplingMeasure`, `sampling_cases_constants`, `partition_sampling_constants`, `nice_sampling_constants` |
| Algorithm 1 (`Mini-batch SSP`) & Polyak projection | `sspStep`, `sspIter`, `sspU`, `sspV`, `sspZ`, `trajMeasure`, `polyak_step_eq_hyperplane_proj`, `sspZ_eq_hyperplane_proj` |
| Lemma 4.1, Lemma 4.2, Eq. (22) & Lemma 4.3 | `spg_basic_descent`, `feasibility_step_contraction`, `dist_sq_rpow_iter_le_prev`, `iter_opt_dist_recurrence` |
| Eq. (24) & Theorem 4.4 | `stepsize_weight_lt_one_iff`, `stepsize_weight_le_lt_one_iff`, `nonstrong_convex_convergence`, `nonstrong_convex_feasibility_convergence`, `nonstrong_convex_feasibility_unconditional` |
| Section 4.1 Eq. (25), Cases 1–2 & $B = 0$ rates | `polyStepsize_convergence_rates`, `polyStepsize_half_convergence_rates`, `case1_minibatch_rates`, `case2_half_subcase_minibatch_rates`, `case2_smooth_subcase_minibatch_rates`, `zero_noise_minibatch_rates`, `zero_noise_const_stepsize_rates` |
| Lemma 4.5, Theorem 4.6 & general-$q$ Hölderian rate | `strongStepsize_eq_min`, `strong_convex_unique_minimizer`, `strong_convex_recurrence`, `strong_convex_convergence`, `strong_convex_convergence_holderian` |
| Section 4.2 $\beta = 1$ mini-batch rates | `constrStepsizeConst_one`, `strong_convex_minibatch_specialization`, `strong_convex_minibatch_large_c` |
| Section 5 Eq. (28) & robust sparse SVM | `constrained_lasso_modeling_equiv`, `robust_sparse_svm_reduction`, `constrained_lasso_minibatch_convergence` |
