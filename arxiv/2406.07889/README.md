# Nonparametric Estimation of Linear Multiplier for Processes Driven by a Bifractional Brownian Motion (`arXiv:2406.07889v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **B. L. S. Prakasa Rao**, *"Nonparametric estimation of linear multiplier for processes driven by a bifractional Brownian motion"*, `arXiv:2406.07889v1` (`arXiv math.ST`, 2024).

## Formalization Notes

The notes below record five mathematical statement discrepancies encountered while formalizing **B. L. S. Prakasa Rao**, *"Nonparametric estimation of linear multiplier for processes driven by a bifractional Brownian motion"*, `arXiv:2406.07889v1` (`main.tex`). For each item, all standing assumptions of `arXiv:2406.07889v1` ($0 < H < 1$, $0 < K \le 1$, and $\frac{1}{2} < H K < 1$) are maintained, and both a compiling counterexample on canonical carriers and the corresponding sharp amended theorem are included in `Papers.arxiv_2406_07889`.

---

### 1. Sign of $\beta_{H,K}$ in the Mixed Partial Covariance Kernel and Asymptotic Variance $\sigma^2_{H,K}$

- **Source location**: `main.tex` (`arXiv:2406.07889v1`), Section 2 (display on lines 267–271), Section 4, Theorem 4.3 (lines 370–376), and Section 5 (lines 422–423 and 504–518).
- **Source statement**: Differentiating $R_{H,K}(t, s) = 2^{-K}[(t^{2H} + s^{2H})^K - |t - s|^{2HK}]$ off the diagonal $t \ne s$, the paper writes
  $$
  \frac{\partial^2 R_{H,K}(t, s)}{\partial t \, \partial s}
  = \alpha_{H,K} (t^{2H} + s^{2H})^{K - 2} (t s)^{2H - 1} - \beta_{H,K} |t - s|^{2HK - 2},
  $$
  with $\alpha_{H,K} = 2^{-K+2} H^2 K (K - 1) \le 0$ and $\beta_{H,K} = 2^{-K+1} H K (2 H K - 1) > 0$, and states the limiting variance in Theorem 4.3 as $\sigma^2_{H,K} = \iint_{\mathbb{R}^2} G(u) G(v) \frac{\partial^2 R_{H,K}(u, v)}{\partial u \, \partial v} \, du \, dv$.
- **Analysis and formal counterexamples**: For $t > s > 0$, $\frac{\partial}{\partial t}|t - s|^{2HK} = 2HK (t - s)^{2HK - 1}$ and $\frac{\partial^2}{\partial s \, \partial t}|t - s|^{2HK} = -2HK(2HK - 1)(t - s)^{2HK - 2}$; multiplying by $-2^{-K}$ yields $+\beta_{H,K}|t - s|^{2HK - 2}$ rather than $-\beta_{H,K}|t - s|^{2HK - 2}$. Moreover, under the change of variables $\tau = t + \varphi_\epsilon u$, $\tau' = t + \varphi_\epsilon v$ at an interior point $t \in (0, T)$, the regular $\alpha_{H,K}$ term scales as $\varphi_\epsilon^2$ (hence contributes $O(\varphi_\epsilon^{2 - 2HK}) \to 0$ after rescaling by $\varphi_\epsilon^{-2HK}$), whereas the singular Riesz term scales as $\varphi_\epsilon^{2HK}$ and yields the exact limiting variance $\sigma^2_{H,K} = +\beta_{H,K} \iint_{\mathbb{R}^2} G(u) G(v) |u - v|^{2HK - 2} \, du \, dv > 0$. Furthermore, $(u v)^{2H - 1}$ is not defined on $(-\infty, 0)$ for generic $H \in (0, 1)$, with $-\beta_{H,K}$ both the off-diagonal covariance density (e.g. at $H = 3/4, K = 1$, where $\alpha_{3/4, 1} = 0$) and the singular variance become strictly negative, and even after fixing the sign of $\beta_{H,K}$ the full two-term covariance integral differs from $\sigma^2_{H,K}$ when $0 < K < 1$:
  - `Papers.arxiv_2406_07889.wrongMixedPartial_neg` (`ErrataKernelDeviation.lean`): `wrongMixedPartial (3 / 4) 1 1 2 = -(3 / 8) < 0`.
  - `Papers.arxiv_2406_07889.neg_singularKernelVar_neg` (`ErrataKernelDeviation.lean`): `-singularKernelVar H K G < 0` for every compactly supported kernel $G$ satisfying $(A_2)$ whenever $0 < H < 1$, $0 < K \le 1$, and $\frac{1}{2} < H K$.
  - `Papers.arxiv_2406_07889.integral_posStepOrderTwoKernel_bifbmSecondDerivKernel_lt_singularKernelVar` and `integral_posStepOrderTwoKernel_bifbmSecondDerivKernel_ne_singularKernelVar` (`ErrataKernelDeviation.lean`): at $(H, K) = (3/4, 4/5)$ ($0 < K < 1$), for the order-$2$ kernel `posStepOrderTwoKernel` supported in $(0, 1] \subseteq [-1, 1]$, the sign-repaired two-term covariance integral is strictly less than `singularKernelVar (3 / 4) (4 / 5) posStepOrderTwoKernel`.
  - `Papers.arxiv_2406_07889.not_tendsto_full_bifbmSecondDerivKernel_variance` (`ErrataNormality.lean`): for $(H, K) = (3/4, 4/5)$, $k = 2$, $x_0 = 1$, $T = 2$, $t = 1$, $\theta \equiv 1$, and `posStepOrderTwoKernel`, the rescaled estimator does not converge in distribution to the normal law whose variance is the two-term covariance integral.
- **Amended formalization**: `ProbabilityTheory.bifbmSecondDerivKernel` and `ProbabilityTheory.integral_Ioc_prod_bifbmSecondDerivKernel` (`PaperLib/Probability/StochasticIntegration/BifractionalKernel/Basic.lean`), together with `Papers.arxiv_2406_07889.singularKernelVar`, `IsCompactKernel.singularKernelVar_pos`, `variance_wienerIntegralL2_kernel_eq`, and `tendsto_scaled_variance_wienerIntegralL2_kernel` (`Defs.lean`, `KernelBasics.lean`).

---

### 2. Instantaneous Strict Pathwise Bound in Lemma 3.1(a)

- **Source location**: `main.tex` (`arXiv:2406.07889v1`), Section 3, Lemma 3.1, equation (3.3) and Proof of (a) (lines 300–317).
- **Source statement**: Lemma 3.1(a) states that with probability one, $|X_t - x_t| < e^{L t} \epsilon |W_t^{H,K}|$ (written $\le$ in equation (3.5) on line 316).
- **Analysis and formal counterexamples**: Grönwall's inequality applied to $u_t \le L \int_0^t u_v \, dv + |\epsilon| |W_t^{H,K}|$ requires a nondecreasing forcing bound (or retains the history integral $\int_0^t L e^{L(t-v)} |\epsilon| |W_v^{H,K}| \, dv$); when $W_t^{H,K}$ returns near $0$ after a nonzero excursion on $(0, t)$, the drift memory keeps $|X_t - x_t| > 0$ while $e^{L t} \epsilon |W_t^{H,K}|$ can be arbitrarily small, and strict inequality $<$ also fails at $t = 0$ where both sides vanish:
  - `Papers.arxiv_2406_07889.not_strict_lt_exp_mul_abs_eval_zero` (`ErrataKernelDeviation.lean`): failure of strict inequality at $t = 0$.
  - `Papers.arxiv_2406_07889.measure_pos_exp_mul_abs_eval_lt_abs_sub` (`ErrataKernelDeviation.lean`): for $H = 3/4, K = 1$ ($H K = 3/4 \in (1/2, 1)$), $x_0 = 0$, $\theta \equiv 1$ ($L = 1$), $\epsilon = 1 > 0$, and $t = 1$, $P(|X_1 - x_1| > e^{1} \cdot 1 \cdot |W_1^{H,K}|) > 0$.
- **Amended formalization**: `Papers.arxiv_2406_07889.abs_sub_limitingODE_le_exp_mul_sSup` establishes the almost-sure running-supremum bound $|X_t - x_t| \le e^{L t} |\epsilon| \sup_{0 \le s \le t} |W_s^{H,K}|$ (matching the form used by the paper itself on line 532 of Section 6), `exists_integral_sSup_sub_limitingODE_sq_le` establishes the $L^2(P)$ maximal bound, and `integral_sub_limitingODE_sq_le` / `sSup_integral_sub_limitingODE_sq_le` (`DeviationBounds.lean`) prove equation (3.4), $\sup_{0 \le t \le T} \mathbb{E}[(X_t - x_t)^2] \le e^{2 L T} \epsilon^2 T^{2 H K}$, unconditionally via the Duhamel representation.

---

### 3. Uniform Consistency over $\Theta_0(L)$ Without a Uniform Lipschitz Bound in Theorem 4.1

- **Source location**: `main.tex` (`arXiv:2406.07889v1`), Section 4 (lines 330–334 and Theorem 4.1, equation (4.2), lines 350–353) and Section 5 (line 415).
- **Source statement**: Section 4 defines $\Theta_0(L)$ as the class of all functions $\theta$ bounded by $L$ (while defining $\Theta_k(L)$ with "$|\theta^{(k)}(x) - \theta^{(k)}(y)| \le L_1 |x - y|$ for some constant $L_1 > 0$"), and Theorem 4.1 asserts $\lim_{\epsilon \to 0} \sup_{\theta \in \Theta_0(L)} \sup_{a \le t \le b} \mathbb{E}_\theta[|\widehat{\theta}_t X_t - \theta(t) x_t|^2] = 0$, using the Lipschitz bound $I_2 \le 3 (B - A) L^2 \varphi_\epsilon^2 \int |u G(u)|^2 \, du$ on line 415.
- **Analysis and formal counterexamples**: Without a uniform Lipschitz constant $L_1$ fixed across the class, for any fixed bandwidth $\varphi_\epsilon > 0$ the oscillatory multipliers $\theta_n(s) = \cos(n (s - 1))$ ($|\theta_n| \le 1$, $\theta_n \in \Theta_0(1, n)$) satisfy $\theta_n(1) x_1 = x_1 \ge e^{-1}$, whereas integration by parts shows $\varphi_\epsilon^{-1} \int_0^2 G((\tau - 1)/\varphi_\epsilon) \theta_n(\tau) x_\tau \, d\tau = O((n \varphi_\epsilon)^{-1}) \to 0$ as $n \to \infty$, keeping the supremum MSE bounded away from $0$ (`\ge 1/16`) for all small $\epsilon > 0$:
  - `Papers.arxiv_2406_07889.not_tendsto_sSup_mse_bounded_without_lipschitz` (`ErrataConsistency.lean`): failure of uniform $L^2(P)$ consistency over $1$-bounded measurable multipliers.
  - `Papers.arxiv_2406_07889.not_tendsto_sSup_mse_unbounded_lipschitz` (`ErrataConsistency.lean`): failure of uniform $L^2(P)$ consistency over $\bigcup_{L_1 > 0} \Theta_0(1, L_1)$ when $L_1$ is existentially quantified rather than uniformly fixed.
- **Amended formalization**: `Papers.arxiv_2406_07889.IsInThetaClass k L L₁` (`Defs.lean`) explicitly fixes both $L$ and the uniform Lipschitz constant $L_1$ (covering $k = 0$ via Section 4's convention $g^{(0)} = g$), under which `kernelEstimator_uniform_consistent` (`KernelEstimator.lean`) establishes Theorem 4.1.

---

### 4. Missing $\varphi_\epsilon^{k+1}$ Factor in the Asymptotic Bias and Interior Condition $0 < t < T$ in Theorem 4.3

- **Source location**: `main.tex` (`arXiv:2406.07889v1`), Section 4, Theorem 4.3 (lines 366–370) and Section 5 (lines 481–485, 494–496, and 521).
- **Source statement**: With $\varphi_\epsilon = \epsilon^{1/(k + 2 - HK)}$ and $\alpha = \frac{k+1}{k + 2 - HK}$ (so $\epsilon^{-\alpha} \varphi_\epsilon^{k+1} = 1$), Theorem 4.3 states that
  $$
  \epsilon^{-\alpha} \left( \widehat{\theta}_t X_t - J(t) - \frac{J^{(k+1)}(t)}{(k+1)!} \int_{-\infty}^\infty G(u) u^{k+1} \, du \right)
  $$
  converges in distribution to $\mathcal{N}(0, \sigma^2_{H,K})$ as $\epsilon \to 0$, without restricting $t$ to $(0, T)$; in equation (5.10) on line 483, the factor $\varphi_\epsilon^{k+1}$ from the $j = k + 1$ Taylor term on line 481 is dropped when writing $\epsilon^{-\alpha} \frac{J_t^{(k+1)}}{(k+1)!} \int G(u) u^{k+1} \, du$.
- **Analysis and formal counterexamples**: Inside the unrescaled parentheses, the $(k+1)$-th order kernel bias of $\widehat{\theta}_t X_t - J(t)$ at an interior point $t \in (0, T)$ is $\varphi_\epsilon^{k+1} \frac{J^{(k+1)}(t)}{(k+1)!} \int G(u) u^{k+1} \, du$ (so after multiplying by $\epsilon^{-\alpha}$ the shift is $\epsilon^{-\alpha} \varphi_\epsilon^{k+1} \mathrm{bias} = 1 \cdot \mathrm{bias}$). Subtracting $\mathrm{bias}$ without $\varphi_\epsilon^{k+1}$ inside $\epsilon^{-\alpha}(\cdots)$ introduces the deterministic drift $(1 - \epsilon^{-\alpha}) \mathrm{bias} \to \pm\infty$ whenever $\mathrm{bias} \ne 0$. Moreover, at the boundary $t = 0$, the integral $\varphi_\epsilon^{-1} \int_0^T G(\tau / \varphi_\epsilon) J(\tau) \, d\tau$ integrates $G$ only over $[0, B]$ rather than $[A, B]$, converging to $J(0) \int_0^B G(u) \, du \ne J(0)$ (even when $\mathrm{bias} = 0$):
  - `Papers.arxiv_2406_07889.not_tendsto_unscaled_bias_estimator` (`ErrataNormality.lean`): for $k = 2 > 1$, $x_0 = 1$, $T = 2$, $t = 1 \in (0, 2)$, $\theta \equiv 1 \in \Theta_3(1, 1)$, and the explicit order-$2$ kernel `cubicMomentKernel`, the unscaled-bias statistic fails to converge weakly in `ProbabilityMeasure ℝ` to any probability measure as $\epsilon \to 0^+$.
  - `Papers.arxiv_2406_07889.not_tendsto_kernelEstimator_at_zero` (`ErrataNormality.lean`): at boundary $t = 0$ with the symmetric order-$2$ kernel `evenOrderTwoKernel` (for which $\int G(u) u^3 \, du = 0$, so both the unscaled and $\varphi_\epsilon^3$-scaled statistics coincide), weak convergence to any probability measure fails as $\epsilon \to 0^+$.
  - `Papers.arxiv_2406_07889.not_tendsto_full_bifbmSecondDerivKernel_variance` (`ErrataNormality.lean`): at $(H, K) = (3/4, 4/5)$ ($0 < K < 1$), $k = 2$, $x_0 = 1$, $T = 2$, $t = 1$, $\theta \equiv 1$, and `posStepOrderTwoKernel`, weak convergence to `gaussianReal 0 σfull2.toNNReal` with the two-term covariance integral variance fails.
- **Amended formalization**: `Papers.arxiv_2406_07889.kernelEstimator_tendsto_gaussianReal` and `kernelEstimator_tendstoInDistribution_gaussianReal` (`AsymptoticNormality.lean`) restore $\varphi_\epsilon^{k+1}$ on the bias term and prove asymptotic normality with variance `singularKernelVar H K G` at every interior time $0 < t < T$ for all kernel orders $k \in \mathbb{N}$ (extending $k > 1$ to $k \ge 0$).

---

### 5. Barrier Nestedness, Variance Scaling, Bandwidth Exponent, and Interior Domain in Section 6 & Theorem 6.1

- **Source location**: `main.tex` (`arXiv:2406.07889v1`), Section 6 (lines 534–585) and Theorem 6.1 (lines 582–585).
- **Source statement**: Section 6 sets $A_t = \{\omega : \inf_{0 \le s \le t} X_s(\omega) \ge \frac{1}{2} x_0 e^{-L t}\}$ and $A = A_T$, defines $dY_t = \theta(t) I(A_t) \, dt + \epsilon 2 x_0^{-1} e^{L T} I(A_t) \, dW_t^{H,K}$ and $\widetilde{\theta}(t) = I(A) \varphi_\epsilon^{-1} \int_0^T G(\frac{t - s}{\varphi_\epsilon}) \, dY_s$, bounds $D_2$ by $3 |\theta(t)|^2 [P(A^c)]^2 = O(\epsilon^4)$ and $D_3$ by $C_3 \epsilon^2 \varphi_\epsilon^{2HK}$ (dropping $\varphi_\epsilon^{-2}$ between lines 545 and 570–574), chooses $\varphi_\epsilon = \epsilon^{1/(\rho - HK)}$ ($\rho = k + \gamma > HK$), and concludes in Theorem 6.1 that for any $[a, b] \subset [0, T]$, $\limsup_{\epsilon \to 0} \sup_{\theta \in \Theta_\rho(L)} \sup_{a \le t \le b} \mathbb{E}[|\widetilde{\theta}(t) - \theta(t)|^2] \epsilon^{-\min(4, \frac{2\rho}{\rho - HK})} < \infty$.
- **Analysis and formal counterexamples**:
  1. Because $e^{-L t} < e^{-L s}$ for $L > 0$ and $0 \le s < t$, the events $\{\inf_{0 \le r \le t} X_r \ge \frac{1}{2} x_0 e^{-L t}\}$ are not nested ($A_T \not\subseteq A_s$), so $I(A) I(A_s)$ does not simplify to $I(A)$ on $[0, T]$.
  2. For the indicator $I(A^c)$, $\mathbb{E}[|I(A^c) \theta(t)|^2] = |\theta(t)|^2 P(A^c) = O(\epsilon^2)$ rather than $|\theta(t)|^2 [P(A^c)]^2 = O(\epsilon^4)$.
  3. Retaining the factor $\frac{\epsilon^2}{\varphi_\epsilon^2}$ in $D_3$ gives $\frac{\epsilon^2}{\varphi_\epsilon^2} O(\varphi_\epsilon^{2HK}) = O(\epsilon^2 \varphi_\epsilon^{2HK - 2})$. Under the paper's bandwidth $\varphi_\epsilon = \epsilon^{1/(\rho - HK)}$, the variance term is of order $\epsilon^2 \varphi_\epsilon^{2HK - 2} = \epsilon^{\frac{2\rho - 2}{\rho - HK}}$; for $\rho = \frac{3}{2}$ ($k = 1, \gamma = \frac{1}{2}$) and $\frac{1}{2} < H K < 1$, the exponent $\frac{1}{3/2 - HK} \in (1, 2)$ is strictly smaller than $\min(4, \frac{3}{3/2 - HK})$, so the rescaled supremum MSE diverges to $+\infty$.
  4. At the boundary endpoint $t = 0$ ($[a, b] \subset [0, T]$ with $a = 0$), $\varphi_\epsilon^{-1} \int_0^T G(-s / \varphi_\epsilon) \theta(s) \, ds$ integrates $G$ only over $[-T/\varphi_\epsilon, 0]$, producing an $O(1)$ boundary bias so $\mathbb{E}[|\widetilde{\theta}(0) - \theta(0)|^2]$ does not even converge to $0$.
  - `Papers.arxiv_2406_07889.exists_measure_pos_unrepairedAltGoodEvent_diff` and `not_nested_unrepaired_altGoodEvent` (`ErrataAlternate.lean`): canonical $(H, K) = (3/4, 1)$ Duhamel SDE solution $X_s = 2 + \epsilon W_s$ ($\theta \equiv 0$, $x_0 = 2$, $L = 1$, $\epsilon > 0$) satisfying $P(A_2^{\mathrm{unrep}} \setminus A_1^{\mathrm{unrep}}) > 0$ and hence $A_2^{\mathrm{unrep}} \not\subseteq A_1^{\mathrm{unrep}}$.
  - `Papers.arxiv_2406_07889.tendsto_altKernelEstimator_wrong_bandwidth_rate_atTop` and `limsup_altKernelEstimator_wrong_bandwidth_rate_eq_top` (`ErrataAlternate.lean`): for $k = 1, \gamma = 1/2$ ($\rho = 3/2 > H K$), $x_0 = 1, L = 1, L_\gamma = 1, T = 2$, $[a, b] = [1/2, 3/2] \subset (0, 2)$, and `boxcarKernel`, the rescaled uniform MSE under $\varphi_\epsilon = \epsilon^{1/(3/2 - HK)}$ diverges to $+\infty$ as $\epsilon \to 0^+$.
  - `Papers.arxiv_2406_07889.altKernelEstimator_endpoint_zero_mse_ge` and `not_tendsto_altKernelEstimator_endpoint_zero_mse` (`ErrataAlternate.lean`): at boundary $t = 0$ with $\theta \equiv 1 \in \Theta_{3/2}(1, 1)$, $\mathbb{E}[(\widetilde{\theta}_0 - \theta(0))^2] \ge \frac{1}{8}$ for all $\epsilon \in \mathbb{R}$ and all $\varphi \in (0, 2)$.
- **Amended formalization**: `Papers.arxiv_2406_07889.altGoodEvent` (`Defs.lean`) defines the nested barrier $A_t = \{\omega : \forall s \in [0, t], \frac{1}{2} x_0 e^{-L s} \le X_s(\omega)\}$ (`altGoodEvent_antitone`), `altKernelEstimator_uniform_mse_bound` proves $\mathbb{E}[(\widetilde{\theta}_t - \theta(t))^2] \le C (\varphi^{2\rho} + \epsilon^2 + \epsilon^2 \varphi^{2HK - 2})$ uniformly on interior intervals $[a, b] \subset (0, T)$, and `altKernelEstimator_convergence_rate` / `limsup_altKernelEstimator_convergence_rate_lt_top` (`AlternateEstimator.lean`) establish the balanced bandwidth $\varphi_\epsilon = \epsilon^{1/(\rho + 1 - HK)}$ and uniform rate $\epsilon^{2\rho / (\rho + 1 - HK)}$ (noting $\frac{2\rho}{\rho + 1 - HK} < 2$ since $H K < 1$, so the $O(\epsilon^2)$ failure-event term is strictly higher-order) for all $k \in \mathbb{N}$ and $\gamma > 0$ with $\rho = k + \gamma > H K$.

## Source & Attribution

- **Title**: *Nonparametric estimation of linear multiplier for processes driven by a bifractional Brownian motion*
- **Author(s)**: B. L. S. Prakasa Rao
- **Copyright**: Copyright © 2024 B. L. S. Prakasa Rao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07889 (`arXiv:2406.07889v1`); `arXiv math.ST (2024)`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, intermediate lemma, main theorem, amended statement, and counterexample witness in `Papers.arxiv_2406_07889` is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture or preprint hypotheses.

Given a bifractional Brownian motion $W^{H,K} = (W_t)_{t \ge 0}$ with parameters $H \in (0, 1)$, $K \in (0, 1]$, and $H K \in (1/2, 1)$ (`ProbabilityTheory.IsBifractionalBrownianMotion`), the paper investigates nonparametric kernel estimation of the unknown linear multiplier $\theta : \mathbb{R} \to \mathbb{R}$ from continuous-time observations of the small-noise linear stochastic differential equation

$$
dX_t = \theta(t) X_t \, dt + \epsilon \, dW_t^{H,K}, \qquad X_0 = x_0, \qquad 0 \le t \le T,
$$

as $\epsilon \to 0^+$:

1. **Bifractional Brownian motion and deterministic Wiener integration** (`PaperLib.Probability.StochasticProcess.BifractionalBrownian`, `PaperLib.Probability.StochasticIntegration.BifractionalKernel.{Basic,SingularPositivity}`, `PaperLib.Probability.StochasticIntegration.BifractionalWiener`): positive semidefiniteness of $R_{H,K}$ via Laplace integral and Schur products, Kolmogorov–Chentsov path-continuous realization, dyadic-chaining $L^2(P)$ maximal inequality, off-diagonal covariance kernel $\frac{\partial^2 R_{H,K}}{\partial u \partial v}$ with positive singular Riesz positivity via Fourier Plancherel representation, and the $L^2((0, T])$ deterministic Wiener integral $I_T(W)(g)$.
2. **Limiting ODE, linear bifractional SDE, and deviation bounds** (Section 3, Lemma 3.1): existence and uniqueness for $dx_t = \theta(t) x_t \, dt$, Duhamel variation-of-constants existence and pathwise uniqueness for $X_t$, the running-supremum Grönwall deviation bound $|X_t - x_t| \le e^{L t} |\epsilon| \sup_{0 \le s \le t} |W_s^{H,K}|$, the $L^2(P)$ maximal deviation inequality, and the unconditional uniform second-moment bound $\sup_{0 \le t \le T} \mathbb{E}[(X_t - x_t)^2] \le e^{2 L T} \epsilon^2 T^{2 H K}$.
3. **Kernel product estimator $\widehat{\theta}_t X_t$** (Sections 4–5, Theorems 4.1–4.3): uniform interior $L^2(P)$ consistency over $\Theta_0(L, L_1)$ (`kernelEstimator_uniform_consistent`), minimax-rate $O(\epsilon^{2(k+1)/(k+2-HK)})$ convergence over $\Theta_{k+1}(L, L_1)$ (`kernelEstimator_convergence_rate`, `limsup_kernelEstimator_convergence_rate_lt_top`), and asymptotic normality (`kernelEstimator_tendsto_gaussianReal`, `kernelEstimator_tendstoInDistribution_gaussianReal`) with strictly positive singular variance $\sigma^2_{H,K} > 0$ for all kernel orders $k \in \mathbb{N}$ at interior times $0 < t < T$.
4. **Alternative estimator $\widetilde{\theta}_t$ for known $x_0 > 0$** (Section 6, Theorem 6.1): nested lower-barrier events $A_t$, $O(\epsilon^2)$ complement probability bound, uniform interior $L^2(P)$ MSE bound over Hölder classes $\Theta_{k+\gamma}(L, L_\gamma)$ ($\rho = k + \gamma > H K$), and uniform rate $O(\epsilon^{2\rho/(\rho + 1 - HK)})$ under bandwidth $\varphi_\epsilon = \epsilon^{1/(\rho + 1 - HK)}$ (`altKernelEstimator_convergence_rate`, `limsup_altKernelEstimator_convergence_rate_lt_top`).
5. **Statement discrepancies and formal counterexamples**: five statement discrepancies in `arXiv:2406.07889v1` are analyzed with compiling counterexamples on canonical carriers in `## Formalization Notes`.

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2406_07889` and are exported by `Papers/arxiv-2406.07889.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2406.07889/Defs.lean` | Core definitions: `limitingODE`, `IsLinearBifbmSDESolution`, `linearBifbmSDESolution`, `IsInThetaClass`, `IsInHolderThetaClass`, `multiplierFlux`, `IsCompactKernel`, `IsOrderKernel`, `toTimeLp`, `linearSDEStochIntegral`, `kernelEstimatorProd`, `singularKernelVar`, `altGoodEvent`, `altKernelEstimator`. |
| `Papers/arxiv-2406.07889/LimitingODE.lean` | Trajectory bounds, Lipschitz continuity, integral equation characterization, and uniqueness for `limitingODE`. |
| `Papers/arxiv-2406.07889/LinearSDE.lean` | Dyadic Riemann sums, Duhamel existence (`isLinearBifbmSDESolution_linearBifbmSDESolution`), and pathwise uniqueness (`isLinearBifbmSDESolution_ae_eq`). |
| `Papers/arxiv-2406.07889/DeviationBounds.lean` | Amended Lemma 3.1(a) running-supremum bound, $L^2(P)$ maximal deviation bound, and unconditional Lemma 3.1(b) supremum $L^2(P)$ bound (`sSup_integral_sub_limitingODE_sq_le`). |
| `Papers/arxiv-2406.07889/MultiplierSmoothness.lean` | Landau–Kolmogorov uniform derivative bounds, Lipschitz and Hölder Taylor remainder estimates, and smoothness of `multiplierFlux`. |
| `Papers/arxiv-2406.07889/KernelBasics.lean` | Compactly supported order-$k$ kernels (including existence `exists_isOrderKernel` for every $k \in \mathbb{N}$), `IsCompactKernel.singularKernelVar_pos`, affine kernel change-of-variables identities, and exact regular-plus-singular Wiener integral variance decomposition. |
| `Papers/arxiv-2406.07889/KernelEstimator.lean` | Uniform interior MSE bounds, Theorem 4.1 (`kernelEstimator_uniform_consistent`), and Theorem 4.2 (`kernelEstimator_convergence_rate`, `limsup_kernelEstimator_convergence_rate_lt_top`). |
| `Papers/arxiv-2406.07889/AsymptoticNormality.lean` | Amended Theorem 4.3 (`kernelEstimator_tendsto_gaussianReal`, `kernelEstimator_tendstoInDistribution_gaussianReal`) and canonical Duhamel instantiations for all $k \in \mathbb{N}$ at $0 < t < T$. |
| `Papers/arxiv-2406.07889/AlternateEstimator.lean` | Section 6 and amended Theorem 6.1: `altGoodEvent_antitone`, `measureReal_compl_altGoodEvent_le`, `altKernelEstimator_uniform_mse_bound`, `altKernelEstimator_convergence_rate`, and `limsup_altKernelEstimator_convergence_rate_lt_top`. |
| `Papers/arxiv-2406.07889/ErrataKernelDeviation.lean` | Counterexamples for Items 1 and 2 of `## Formalization Notes` (`wrongMixedPartial_neg`, `neg_singularKernelVar_neg`, `integral_posStepOrderTwoKernel_bifbmSecondDerivKernel_ne_singularKernelVar`, `not_strict_lt_exp_mul_abs_eval_zero`, `measure_pos_exp_mul_abs_eval_lt_abs_sub`). |
| `Papers/arxiv-2406.07889/ErrataConsistency.lean` | Counterexamples for Item 3 of `## Formalization Notes` (`not_tendsto_sSup_mse_unbounded_lipschitz`, `not_tendsto_sSup_mse_bounded_without_lipschitz`). |
| `Papers/arxiv-2406.07889/ErrataNormality.lean` | Counterexamples for Items 1 and 4 of `## Formalization Notes` (`not_tendsto_unscaled_bias_estimator`, `not_tendsto_kernelEstimator_at_zero`, `not_tendsto_full_bifbmSecondDerivKernel_variance`). |
| `Papers/arxiv-2406.07889/ErrataAlternate.lean` | Counterexamples for Item 5 of `## Formalization Notes` (`exists_measure_pos_unrepairedAltGoodEvent_diff`, `not_nested_unrepaired_altGoodEvent`, `tendsto_altKernelEstimator_wrong_bandwidth_rate_atTop`, `limsup_altKernelEstimator_wrong_bandwidth_rate_eq_top`, `altKernelEstimator_endpoint_zero_mse_ge`, `not_tendsto_altKernelEstimator_endpoint_zero_mse`). |
