# Anisotropic Gaussian Smoothing for Gradient-based Optimization (`arXiv:2411.11747v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies observed between the compiled text of `main.tex` (`arXiv:2411.11747v1`) and the verified mathematical statements formalized in `Papers.arxiv_2411_11747`. Each discrepancy below has an amended theorem in the formalization, and compiling counterexamples on canonical carriers refute the unamended claims in Items 1–4, Item 5 (`M ≥ 𝔼[‖∇ f_k‖²]` and the `- ∑ B` sign in `C_1`), Item 6, and Item 7 (while Item 5 also notes the algebraic derivation discrepancy in `C_3`).

### 1. Lemma 2.5(b) (`main.tex:385-392`): Outer Squares on Commuting Eigenvalue Differences

- **Compiled statement**: For commuting symmetric invertible $\Sigma, T \in \mathbb{R}^{d \times d}$ with eigenvalues $\sigma_i, \tau_i$ of $\Sigma^2, T^2$ (`main.tex:385-392, 1079-1120`), part (b) displays
  $$|f_{\Sigma}(x) - f_{T}(x)| \le \frac{Ld}{4}\left(\bigl(\max_{1 \le i \le d}(0, \sigma_i - \tau_i)\bigr)^2 + \bigl(\max_{1 \le i \le d}(0, \tau_i - \sigma_i)\bigr)^2\right),$$
  putting outer squares on the eigenvalue-difference terms (repeated in Appendix A `main.tex:1117-1118` by writing $\|(D_\Sigma - D_T)_+\|^2$ instead of $\|\sqrt{(D_\Sigma - D_T)_+}\|^2 = \|(D_\Sigma - D_T)_+\|$, whereas the non-commuting "Otherwise" branch `main.tex:393-401, 1124-1170` proves the valid bound $\frac{Ld}{4}(\|\Sigma^2\| + \|T^2\| - 2\min_{1 \le i \le d}(\sigma_i, \tau_i))$).
- **Counterexample (`different_smoothing_commute_sq_counterexample`, `SmoothingComparison.lean`)**: Take $d = 1$, $f(x) = x_0^2$ ($L = 2$), $\Sigma = \mathrm{diag}(1/2)$, $T = \mathrm{diag}(1/4)$. Here $\sigma_1 = 1/4$, $\tau_1 = 1/16$, $|f_\Sigma(0) - f_T(0)| = 3/32$, whereas the outer-squared right-hand side equals $\frac{2 \cdot 1}{4} (3/16)^2 = 9/512 < 3/32$.
- **Amended formalization**: `exists_eigenvalues_abs_gaussianSmooth_sub_le_of_commute` and `abs_gaussianSmooth_sub_le_of_commute` prove the linear-in-$(\sigma_i - \tau_i)$ commuting bound, and `abs_gaussianSmooth_sub_le_general` proves the general symmetric bound `(L * d / 4) * (‖S ^ 2‖ + ‖T ^ 2‖ - 2 * α)` (`α = ⨅ i, min (hS2.eigenvalues i) (hT2.eigenvalues i)`).

### 2. Theorem 3.1 (`main.tex:436-448`): Missing $\lambda^{-1}$ Factor, Omitted $\lambda L \le 1$, and Reversed Switching Weights

- **Compiled statement**: Theorem 3.1 requires only $\lambda > 0$ (from Algorithm 1) and states
  $$f(x_T) - f(x_*) \le \frac{1}{2T}\|x_0 - x_*\|^2 + \frac{1}{T}\left(\frac{Ld}{4}\sum_{t=1}^{T}\|\Sigma_t\|^2 + \sum_{t=1}^{T-1} t B(\Sigma_{T-t}, \Sigma_{T-t+1})\right),$$
  omitting $\lambda^{-1}$ in front of $\|x_0 - x_*\|^2 / (2T)$, omitting the step-size condition $\lambda L \le 1$ used in the one-step descent inequality in Appendix B (`main.tex:1220`), and reversing the weights in the switching sum (`main.tex:444, 1294`) as $\sum_{t=1}^{T-1} t B(\Sigma_{T-t}, \Sigma_{T-t+1})$ instead of $\sum_{t=1}^{T-1} t B(\Sigma_{t+1}, \Sigma_t)$ (late switches carry larger weights because early smoothing matrices remain present in the final $\Sigma_T$ comparison).
- **Counterexamples**:
  - `agsgd_convex_paper_counterexample` (`GradientDescent.lean`): On $d = 1$ with $f(x) = x_0^2$ ($L = 2$, $x_* = 0$), $x_0 = e_0$, $\Sigma_t = \mathrm{diag}(1/10)$, $\lambda = 1/10$ (so $\lambda L = 1/5 \le 1$), and $T = 1$, we have $f(x_1) - f(x_*) = 16/25 = 0.64$, whereas the displayed right-hand side without $\lambda^{-1}$ equals $1/2 + (1/2)(1/100) = 101/200 = 0.505 < 16/25$.
  - `agsgd_convex_reversed_weights_counterexample` (`ErrataCounterexamples.lean`): On $d = 1$ with $f(x) = x_0^2/2$ ($x_0 \le 0$) and $x_0^2/6$ ($x_0 > 0$) ($L = 1$, $x_* = 0$), $x_0 = 0$, $\lambda = 1$ ($\lambda L = 1 \le 1$), $T = 200$, $\Sigma_t = \mathrm{diag}(10^{-3})$ ($t < 199$), and $\Sigma_{199} = \mathrm{diag}(1)$, all hypotheses and the $(2\lambda T)^{-1}$ factor hold, yet $f(x_{200}) - f(x_*)$ strictly exceeds the bound carrying reversed weights $\sum_{t=1}^{T-1} t B(\Sigma_{T-t}, \Sigma_{T-t+1})$.
- **Amended formalization**: `agsgd_convex_convergence` assumes `0 < lam` and `lam * L ≤ 1` and proves `(2 * lam * T)⁻¹ * ‖x0 - xStar‖ ^ 2 + T⁻¹ * ((L * d / 4) * ∑ t ∈ Finset.range T, ‖S t‖ ^ 2 + ∑ t ∈ Finset.range (T - 1), ((t : ℝ) + 1) * B (S (t + 1)) (S t))`.

### 3. Theorem 3.2 (`main.tex:461-474`): Omitted Step-Size Condition $\lambda L \le 1$

- **Compiled statement**: Theorem 3.2 omits the step-size assumption $\lambda L \le 1$ (using only $\lambda > 0$ from Algorithm 1, while Appendix B's proof relies on the descent inequality from Theorem 3.1 and has typo `t` for $\lambda$ in `main.tex:1343-1354`).
- **Counterexample (`agsgd_nonconvex_paper_counterexample`, `GradientDescent.lean`)**: On $d = 1$ with $f(x) = x_0^2$ ($L = 2$, $f^* = 0$), $x_0 = e_0$, $\Sigma_t = \mathrm{diag}(1/10)$, $\lambda = 10 > 0$, and $T = 2$, all standing and local hypotheses without $\lambda L \le 1$ hold, yet $\|\nabla f(x_t)\|^2 \ge 4$ for all $t \le 2$ whereas the unguarded right-hand side evaluates to $479/250 = 1.916 < 4$ under both $0 \le t < T$ and $1 \le t \le T$ iterate indexing.
- **Amended formalization**: `agsgd_nonconvex_avg_grad_sq_le` and `agsgd_nonconvex_convergence` (along with the tighter Corollary 2.4 versions `agsgd_nonconvex_avg_grad_sq_le_cor24` and `agsgd_nonconvex_convergence_cor24`) include `hlamL : lam * L ≤ 1`.

### 4. Theorem 4.1 (`main.tex:512-528`): Unsquared $\lambda$ in the Second-Moment Hypothesis

- **Compiled statement**: Theorem 4.1 assumes $\mathbb{E}[\|\nabla f_k\|^2] \le \lambda$ (unsquared $\lambda$) while concluding an upper bound with $L\lambda^2$ (matching $\mathbb{E}[\|\nabla f_k\|^2] \le \lambda^2$ used in Appendix C, `main.tex:1485`, to apply Corollary 2.4).
- **Counterexample (`agssgd_paper_unsquared_lam_counterexample`, `StochasticGradientDescent.lean`)**: On $d = 1$, $K = 2$ with $f_k(x) = \frac{1}{10} h(x_0)$ where $h$ is the unit Huber scalar function ($L = 1/10$, $f^* = 0$), $\lambda = 1/100$, $x_0 = e_0$, $\Sigma_t = \mathrm{diag}(1/1000)$, $\eta_t = 10$, and $T = 1$, the unsquared condition $\frac{1}{2}\sum_k \|\nabla f_k(x)\|^2 \le 1/100 = \lambda$ holds everywhere, yet $\mathbb{E}[\|\nabla f_{\Sigma_0}(x_0)\|^2]$ strictly exceeds the upper bound containing $L\lambda^2$.
- **Amended formalization**: `agssgd_weighted_sum_grad_sq_le` and `agssgd_convergence` assume `K⁻¹ * ∑ k, ‖gradf k x‖ ^ 2 ≤ lam ^ 2` together with component differentiability and `L`-smooth average `fBar` (using the sharper Corollary 2.4 bound `(3 + d)^3 / 8` directly, alongside the `_of_finAvg_smooth` corollaries when all components are `L`-smooth).

### 5. Lemma D.1 & Theorem D.2 (`main.tex:1605-1628, 1854-1877, 1956-1975`): `M ≥ 𝔼[‖∇ f_k‖²]`, `C_1` Sign, and `C_3` Formula

- **Compiled statements** (taking $\epsilon > 0$, the tacit denominator requirement in $D_i, C_2, C_3$):
  1. Lemma D.1 (`main.tex:1627`) and Theorem D.2 (`main.tex:1859`) state $M \ge \mathbb{E}[\|\nabla f_k(x)\|^2]$ rather than a uniform norm bound $\|\nabla f_k(x)\| \le M$ (whereas Appendix D's proofs bound $\|m_t\| \le M$ and $v_t \le M^2$ pointwise from $\|\nabla f_k\| \le M$).
  2. Theorem D.2 (`main.tex:1873-1875, 1956-1975`) defines
     $$C_1 = \frac{\sqrt{M^2 + \epsilon}}{1 - \beta}\left(f(x_0) - f^\star - \sum_{t=1}^{T} B(\Sigma_t, \Sigma_{t-1})\right)$$
     with a minus sign (whereas Appendix D, `main.tex:1940, 1952, 1963`, adds $+\sum_{t=1}^T B(\Sigma_t, \Sigma_{t-1})$), and in `C_3` writes
     $$C_3 = \frac{M^2 L C_0^2(2 + \widetilde{M})\sqrt{M^2 + \epsilon}}{\epsilon C_0^2(1 - \beta)^2}$$
     from an algebraic simplification error in `main.tex:1956-1967` that drops a `+` sign, replaces $\widetilde{C_0}^2 / C_0^2$ with $C_0^2 / C_0^2$, and merges the $2 M^2 L / \epsilon$ and $M \widetilde{M} / \sqrt{\epsilon}$ coefficients (though the formalization avoids $\widetilde{C_0}/C_0$ via AM–GM and carries the valid numerator $(2 M^2 L + M \sqrt{\epsilon}\,\widetilde{M})\sqrt{M^2 + \epsilon}$; `C_3` is noted here as a proof/formula derivation discrepancy).
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `agsadam_c1_sign_counterexample`: On $d = 1$, $K = 2$ with $f_k(x) = h(x_0)$ ($L = 1$, $M = 1$, $f^* = 0$), $x_0 = 0$, $\Sigma_t = \mathrm{diag}(2)$, $B(\Sigma_1, \Sigma_2) = \frac{1}{4}\|\Sigma_1^2 - \Sigma_2^2\|$ (so $\sum_{t=1}^\infty B(\Sigma_t, \Sigma_{t-1}) = 1 < \infty$), $\widetilde{B}(\Sigma_1, \Sigma_2) = \|\Sigma_1 - \Sigma_2\| / \sqrt{2}$, $\epsilon = 1$, $\beta_t = 1/2$, $\theta_t = 9999/10000$, $\alpha_t = \eta_t = 1/100$, $\widetilde{M} = 1 > 0$, and $T = 1$, all standing hypotheses hold yet the RHS with $-\sum B$ in $C_1$ is strictly negative while the LHS expected squared gradient norm is nonnegative.
  - `agsadam_lemma19_M_sq_counterexample`: On $d = 1$, $K = 1$ with $f_0(x) = 10^{-4} h(100 x_0)$ (`‖∇ f_0‖ ≤ 10⁻²`, so $\mathbb{E}[\|\nabla f_0\|^2] \le 10^{-4} = M$), $x_0 = 1/50$, $\Sigma_t = \mathrm{diag}(10^{-4})$, $\beta_t = 0$, $\theta_t = 1/2$, and $\epsilon = 10^{-8}$, the Lemma D.1 bound fails (`agsadamTheta ... 1 < agsadamD ... 0` and `agsadamTheta ... 2 < agsadamD ... 1`).
  - `agsadam_rate_M_sq_counterexample`: With the same parameters, $\alpha_t = \eta_t = 1/100$, $B(\Sigma_1, \Sigma_2) = \frac{1}{4}\|\Sigma_1^2 - \Sigma_2^2\|$ ($\sum_{t=1}^\infty B(\Sigma_t, \Sigma_{t-1}) = \frac{1}{4} \cdot 10^{-8} < \infty$), $\widetilde{B}(\Sigma_1, \Sigma_2) = \|\Sigma_1 - \Sigma_2\| / \sqrt{2}$, and $\widetilde{M} = 1$, Theorem D.2 fails at $T = 1$ under both the paper's `C3` and the repaired `C3` when assuming only $\mathbb{E}[\|\nabla f_k\|^2] \le M$.
- **Amended formalization**: `agsadam_theta_succ_ge` (`Adam.lean`), `agsadam_weighted_sum_le`, `agsadam_rate`, `agsadam_almost_sure_rate`, and `agsadam_convergence` (`AdamConvergence.lean`) require `0 < eps` (the tacit denominator condition) and `‖gradf k x‖ ≤ M`, carry `+ ∑ B` in `C1`, and carry `(2 * M ^ 2 * L + M * Real.sqrt eps * M_tilde) * Real.sqrt (M ^ 2 + eps)` in `C3`; additionally, `agsadam_almost_sure_rate_of_gradSq_le` and `agsadam_convergence_of_gradSq_le` deduce `‖gradf k x‖ ≤ √(K * lam)` directly from `K⁻¹ * ∑ k, ‖gradf k x‖ ^ 2 ≤ lam` (`main.tex:579, 2155`).

### 6. Section 6 (Zero-Order Gradient Estimate, `main.tex:688-700`): Forward-Difference Scaling Factor

- **Compiled statement**: Section 6 lists $\delta_{\Sigma}(x, u) = \frac{f(x + \Sigma u) - f(x)}{2}$ alongside the central difference $f(x + \Sigma u) - f(x - \Sigma u)$ for approximating $\nabla f_\Sigma(x)$ via $\frac{1}{N}\sum_{n=1}^N \delta_\Sigma(x, u_n) \Sigma^{-1} u_n$ with $u_n$ sampled from the $d$-dimensional standard normal distribution.
- **Counterexample (`paperForwardDiff_bias_counterexample`, `NumericalMethods.lean`)**: Under the paper's Gaussian weight $e^{-\|u\|^2}/\pi^{d/2}$ (`gaussianWeightMeasure d`), the central-difference integral of $(f(x + \Sigma u) - f(x - \Sigma u))\Sigma^{-1} u$ equals $\nabla f_\Sigma(x)$, whereas `paperForwardDiff` $(f(x + \Sigma u) - f(x))/2$ integrates to $\frac{1}{4}\nabla f_\Sigma(x)$ (`integral_paperForwardDiff_eq_quarter_gradient`, refuted for unbiasedness on $d = 1, \Sigma = I_1, f(x) = x_0$). Moreover, when sampling $u_n$ from unrescaled `stdGaussian` ($\mathcal{N}(0, I_d)$) rather than $(\sqrt{2})^{-1} u_n$, `f(x + Σ u)` computes $f_{\sqrt{2}\Sigma}(x)$ and `paperForwardDiff` integrates to $\frac{1}{2}\nabla f_{\sqrt{2}\Sigma}(x)$ (`integral_paperForwardDiff_stdGaussian_eq_half_gradient`).
- **Amended formalization**: `zeroOrderForwardDiff` uses factor $2(f(x + \Sigma u) - f(x))$, proving unbiasedness under `gaussianWeightMeasure` (`integral_zeroOrderForwardDiff_eq_gradient`, `integral_mcZeroOrderGrad_forward_eq_gradient`), and `mcZeroOrderGradStdNormal` rescales standard normal draws by $(\sqrt{2})^{-1}$ (`integral_mcZeroOrderGradStdNormal_central_eq_gradient`, `integral_mcZeroOrderGradStdNormal_forward_eq_gradient`).

### 7. Section 6 Benchmark $F_5$ (`main.tex:763-766`): Variable Typo in Rosenbrock Display

- **Compiled statement**: The display for $F_5$ (labeled $F_6$) writes $100(z_{i+1} - x_i^2)^2 + (x_i - 1)^2$ while earlier text (`main.tex:715-717`) sets $z = R(x - x_{\mathrm{opt}})$ as the transformed coordinate and states $F_5$ as the standard Rosenbrock function with global minimum $0$.
- **Counterexample (`rosenbrock_mixed_var_counterexample`, `BenchmarkFunctions.lean`)**: For $d = 3$ with identity rotation $R = I_3$ and $x_{\mathrm{opt}} = (1, 1, 1)$, literal evaluation of $\sum_{i=1}^{d-1}(100(z_{i+1} - x_i^2)^2 + (x_i - 1)^2)$ gives `200` at $x_{\mathrm{opt}}$ and is strictly positive for all $x \in \mathbb{R}^3$, so it never attains global minimum $0$.
- **Amended formalization**: `rosenbrockFun` (`BenchmarkFunctions.lean`) uses the consistent Rosenbrock formula $\sum_{i=1}^{d-1}(100(x_{i+1} - x_i^2)^2 + (x_i - 1)^2)$, matching the stated global minimum `0` at `(1, ..., 1)` (`rosenbrockFun_eq_zero_iff`, `isMinOn_rosenbrockFun`), composed with the rotation/shift pullback `benchmarkPullback`.

## Source & Attribution

- **Title**: *Anisotropic Gaussian Smoothing for Gradient-based Optimization*
- **Author(s)**: Andrew Starnes, Guannan Zhang, Viktor Reshniak, Clayton Webster
- **Copyright**: Copyright © 2024 Andrew Starnes, Guannan Zhang, Viktor Reshniak, Clayton Webster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11747 (`arXiv:2411.11747v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This directory contains a complete Lean 4 formalization of the compiled mathematical definitions, lemmas, propositions, theorems, corollaries, algorithms, zero-order gradient estimators, and benchmark test functions from `main.tex` (`arXiv:2411.11747v1`). All results are proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or open-conjecture assumptions. Empirical runtime plots and heuristic CMA covariance-adaptation schedules tested in Section 6 (as opposed to the Monte Carlo gradient estimators and the five benchmark functions $F_1$–$F_5$) are outside the scope of mathematical proof and are not modeled as convergence theorems.

Where statement discrepancies appear in `arXiv:2411.11747v1`, both explicit counterexamples to the unamended displays and sharp amended theorems are proved and documented in `## Formalization Notes`.

## Module Map

All declarations reside in `namespace Papers.arxiv_2411_11747` on `EuclideanSpace ℝ (Fin d)` and `Matrix (Fin d) (Fin d) ℝ`, reusing `TauCeti.HasLipschitzGrad`, `stdGaussian`, `multivariateGaussian`, `Measure.infinitePi`, `ProbabilityTheory.uniformFinMeasure`, `MeasureTheory.ae_summable_of_nonneg_of_summable_integral`, `ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ`, `Optimization.huber`, and `PaperLib` randomized-stopping infrastructure:

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| `GaussianMoments.lean` | Smoothing operator `f_Σ`, Gaussian weight measure & probability bridges, Gaussian moments | `gaussianSmooth`, `gaussianSmoothGrad`, `gaussianSmoothZeroOrderGrad`, `gaussianSmooth_eq_gaussianSmoothCov`, `gaussianWeight_integral_norm_sq` |
| `GaussianDifferentiation.lean` | Parametric differentiation under the integral sign (first-order, bounded-gradient, zero-order) | `hasFDerivAt_gaussianSmooth_of_hasLipschitzGrad`, `hasFDerivAt_gaussianSmooth_zeroOrder_of_bound`, `gradient_gaussianSmooth_eq_zeroOrder`, `gradient_gaussianSmooth_of_bounded_grad` |
| `SmoothingProperties.lean` | Lemmas 2.1–2.3 and Corollary 2.4: smoothness, convexity, rigidity, approximation, gradient bounds | `gaussianSmooth_hasLipschitzGrad`, `gaussianSmooth_convexOn`, `lt_gaussianSmooth_of_nonconst`, `abs_gaussianSmooth_sub_le`, `norm_grad_sq_le_two_mul_gaussianSmoothGrad_sq` |
| `SmoothingComparison.lean` | Lemma 2.5: semigroup identity, commuting/general symmetric comparison, Loewner order, counterexample | `gaussianSmooth_gaussianSmooth_eq`, `exists_eigenvalues_abs_gaussianSmooth_sub_le_of_commute`, `abs_gaussianSmooth_sub_le_general`, `abs_gaussianSmooth_sub_le_of_posSemidef`, `different_smoothing_commute_sq_counterexample` |
| `NumericalMethods.lean` | Section 6 zero-order Monte Carlo estimators, unbiasedness, and bias analysis | `zeroOrderCentralDiff`, `zeroOrderForwardDiff`, `paperForwardDiff`, `mcZeroOrderGrad`, `mcZeroOrderGradStdNormal`, `paperForwardDiff_bias_counterexample` |
| `BenchmarkFunctions.lean` | Section 6 coordinate pullback and benchmark functions $F_1$–$F_5$ | `boxDomain`, `benchmarkPullback`, `sphereFun`, `ellipsoidalFun`, `differentPowersFun`, `powellFun`, `rosenbrockFun` |
| `GradientDescent.lean` | Section 3 & Appendix B: AGS-GD convex and non-convex convergence, witness, counterexamples | `agsgdIter`, `agsgd_convex_convergence`, `agsgd_nonconvex_convergence`, `agsgd_nonconvex_convergence_cor24`, `agsgd_witness`, `agsgd_convex_paper_counterexample`, `agsgd_nonconvex_paper_counterexample` |
| `StochasticGradientDescent.lean` | Section 4 & Appendix C: AGS-SGD finite-sum linearity, convergence, witness, counterexample | `unifSampleMeasure`, `gaussianSmooth_finAvg`, `agssgdIter`, `agssgd_convergence`, `agssgd_witness`, `agssgd_paper_unsquared_lam_counterexample` |
| `Adam.lean` | Section 5 & Appendix D: AGS-Adam update, direction stability, and Lemma D.1 | `AgsAdamState`, `adamDir`, `agsadamIter`, `agsadam_theta_succ_ge`, `agsadam_inner_prod_lower_bound`, `sum_eta_mul_geom_sum_lt_le`, `sum_eta_mul_geom_sum_le_of_antitone` |
| `AdamConvergence.lean` | Section 5 & Appendix D: Theorems D.2, D.3, and 5.1, `gradSq`-bound direct forms, 2D witness | `agsadam_weighted_sum_le`, `agsadam_rate`, `agsadam_almost_sure_rate`, `agsadam_almost_sure_rate_of_gradSq_le`, `agsadam_convergence`, `agsadam_convergence_of_gradSq_le`, `agsadam_witness` |
| `ErrataCounterexamples.lean` | Genuine-carrier counterexamples for Theorem 3.1, Lemma D.1, and Theorem D.2 | `agsgd_convex_reversed_weights_counterexample`, `agsadam_c1_sign_counterexample`, `agsadam_lemma19_M_sq_counterexample`, `agsadam_rate_M_sq_counterexample` |

## Verification

Built and checked on a frozen git `HEAD` using:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2411_11747`
- `lake exe axioms --module Papers.arxiv_2411_11747`
