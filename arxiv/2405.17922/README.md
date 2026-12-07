# Stochastic Optimization Schemes for Performative Prediction with Nonconvex Loss (`arXiv:2405.17922`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Missing Square on the Smoothness Constant $L$ in Appendix E (Line 974) and Theorem 2 (Line 547)

- **Compiled Location**: `main_noncvx.tex` (`arXiv:2405.17922`), Appendix E (Proof of Theorem 2, line 974, step $(b)$) and Theorem 2 (line 547).
- **Statement in Source**: When bounding the inner-to-outer gradient discrepancy $\sum_{k=0}^{K-1} \mathbb{E}\|\nabla J(\theta_{t,k}; \theta_t)\|^2$, line 974 writes
  $$
  \sum_{k=0}^{K-1} \mathbb{E}\left[\frac{1}{2}\|\nabla J(\theta_t; \theta_t)\|^2 - \|\nabla J(\theta_{t,k}; \theta_t) - \nabla J(\theta_t; \theta_t)\|^2\right]
  \ge \frac{1}{2} K \mathbb{E}\|\nabla J(\theta_t; \theta_t)\|^2 - L \sum_{k=0}^{K-1} \mathbb{E}\|\theta_{t,k} - \theta_t\|^2,
  $$
  which propagates through lines 976–1000 to the third term $\frac{2 L G^2}{3 T}$ in Theorem 2 (line 547).
- **Why It Is False Under Standing Assumptions**: Assumption A1 states that $\nabla \ell(\cdot; z)$ is $L$-Lipschitz, i.e., $\|\nabla J(\theta_{t,k}; \theta_t) - \nabla J(\theta_t; \theta_t)\| \le L \|\theta_{t,k} - \theta_t\|$. Squaring both sides yields
  $$
  \|\nabla J(\theta_{t,k}; \theta_t) - \nabla J(\theta_t; \theta_t)\|^2 \le L^2 \|\theta_{t,k} - \theta_t\|^2,
  $$
  with $L^2$ rather than $L$. When $L > 1$, the un-squared inequality with $L$ fails even for deterministic quadratic objectives.
- **Explicit Counterexample**: Formalized in [`Papers/arxiv_2405_17922/ErrataCounterexample.lean`](Papers/arxiv_2405_17922/ErrataCounterexample.lean) as `Papers.arxiv_2405_17922.appendixE_line974_counterexample`. On $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`) with constant Dirac distribution $\mathcal{D}(\theta) = \delta_0$ ($\epsilon = 0$) and the $C^{1,1}$ clamped quadratic loss $\ell(\theta; z) = 2\theta_0^2$ on $[-2, 2]$ (smoothly extended to $[0, 16]$ on $\mathbb{R}$), all standing assumptions hold with $L = 4$, $\ell^\star = 0$, $\sigma_0 = \sigma_1 = 0$, $L_0 = 8$, $\ell_{\max} = 16$, and $G = 8$. For $K = 4$, $T = 1$, $\gamma = 1 / (K\sqrt{T}) = 1/4$, and $\theta_0 = (2)$, the inner iterates are $\theta_{0,0} = (2)$ and $\theta_{0,1} = \theta_{0,2} = \theta_{0,3} = \theta_{0,4} = (0)$, giving
  $$
  \sum_{k=0}^{3} \|\nabla J(\theta_{0,k}; \theta_0)\|^2 = 64, \qquad
  \frac{K}{2}\|\nabla J(\theta_0; \theta_0)\|^2 = 128, \qquad
  \sum_{k=0}^{3} \|\theta_{0,k} - \theta_0\|^2 = 12.
  $$
  The un-squared Appendix E bound asserts $64 \ge 128 - 4 \cdot 12 = 80$ (or $16 \ge 20$ after dividing by $K = 4$), which is false (`64 < 80`), whereas the amended bound with $L^2 = 16$ asserts $64 \ge 128 - 16 \cdot 12 = -64$, which holds.
- **Formalization**: Replacing $L$ by $L^2$ in step $(b)$ of Appendix E (line 974) yields
  $$
  \sum_{k=0}^{K-1} \mathbb{E}\|\nabla J(\theta_{t,k}; \theta_t)\|^2
  \ge \frac{K}{2}\mathbb{E}\|\nabla J(\theta_t; \theta_t)\|^2 - L^2 G^2 \gamma^2 \frac{K^3}{3}
  $$
  (`Papers.arxiv_2405_17922.sum_inner_grad_norm_sq_ge` in [`Papers/arxiv_2405_17922/LazyDeployment.lean`](Papers/arxiv_2405_17922/LazyDeployment.lean)), and replacing $\frac{2 L G^2}{3 T}$ by $\frac{2 L^2 G^2}{3 T}$ in Theorem 2 yields
  $$
  \mathbb{E}\bigl[\|\nabla J(\theta_{\mathsf{T}}; \theta_{\mathsf{T}})\|^2\bigr]
  \le \frac{8\Delta_0}{\sqrt{T}} + \frac{4 L \sigma_0^2}{K \sqrt{T}} + \frac{2 L^2 G^2}{3 T}
    + \frac{8\tilde{L}\epsilon}{K}\Bigl(\sqrt{2K}\sigma_0 + 2(K + \sigma_1^2)\tilde{L}\epsilon\Bigr),
  $$
  preserving the $\mathcal{O}(1/\sqrt{T})$ rate and $\mathcal{O}((\tilde{L}\epsilon)^2)$ bias level (`lazyDeployment_prod_rate_of_w1`, `lazyDeployment_prod_rate_of_tv`, `lazyDeployment_stopping_rate_of_w1`, `lazyDeployment_stopping_rate_of_tv` in [`Papers/arxiv_2405_17922/LazyDeployment.lean`](Papers/arxiv_2405_17922/LazyDeployment.lean)).

## Source & Attribution

- **Title**: *Stochastic Optimization Schemes for Performative Prediction with Nonconvex Loss*
- **Author(s)**: Qiang Li, Hoi-To Wai
- **Copyright**: Copyright © 2024 Qiang Li, Hoi-To Wai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.17922 (`arXiv:2405.17922v3`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical framework, assumptions, descent lemmas, convergence theorems, and sensitivity remarks of Qiang Li and Hoi-To Wai, *"Stochastic Optimization Schemes for Performative Prediction with Nonconvex Loss"* (`arXiv:2405.17922`, compiled source `main_noncvx.tex`), completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2405_17922`.

## Module Map

- [`Papers/arxiv_2405_17922.lean`](Papers/arxiv_2405_17922/): Public root module re-exporting all formalization leaves.
- [`Papers/arxiv_2405_17922/Defs.lean`](Papers/arxiv_2405_17922/Defs.lean): Performative risk $V(\theta)$, decoupled risk $J(\theta_1; \theta_2)$, decoupled partial gradient $\nabla J(\theta_1; \theta_2)$, $\delta$-stationary performative stable ($\delta$-SPS) and exact SPS solutions (Definition 1, Eq. (5)), connection to performative stability (Eq. (4)) under strong convexity (Remark L223), standing assumptions A1, A2, W1, W2, C1, C2, and A3, one-step conditional descent (Lemma 1), decoupled-risk Lipschitz bounds under Wasserstein-1 (Lemma 2) and total variation (Lemma 3), and the $W_1 \le \mathrm{diam}(\mathsf{Z})\,\delta_{\mathrm{TV}} \le \frac{1}{2}\mathrm{diam}(\mathsf{Z})\sqrt{\chi^2}$ hierarchy (Remark L379).
- [`Papers/arxiv_2405_17922/GreedyDeployment.lean`](Papers/arxiv_2405_17922/GreedyDeployment.lean): Greedy deployment stochastic gradient scheme (`SGD-GD`, Eq. (2)), time-varying Lyapunov decomposition (Section 3, Appendix D), time-varying step-size convergence (Theorem 1), constant step-size $\gamma_t = 1/\sqrt{T}$ convergence with randomized stopping (Corollary 1), deterministic $\mathcal{O}(\epsilon^2)$-SPS specialization (Remark L470), arbitrary-sensitivity regime $\epsilon \ge 0$ (Remark L474), asymmetric-Jacobian non-gradient vector field example (Remark L226), and nonconvex sigmoid non-vacuity witness (Section 5).
- [`Papers/arxiv_2405_17922/LazyDeployment.lean`](Papers/arxiv_2405_17922/LazyDeployment.lean): Double-loop lazy deployment SGD scheme (Section 4), inner-epoch descent and martingale-difference cumulative drift control (Appendix E), repaired inner-to-outer stationary gradient lower bound (Appendix E), and constant step-size $\gamma = 1/(K\sqrt{T})$ convergence under both Wasserstein and total-variation sensitivity regimes (Theorem 2, with the repaired $2 L^2 G^2 / (3 T)$ variance-drift term).
- [`Papers/arxiv_2405_17922/ErrataCounterexample.lean`](Papers/arxiv_2405_17922/ErrataCounterexample.lean): Explicit 1-dimensional Euclidean counterexample (`ErrataSpace = EuclideanSpace ℝ (Fin 1)`) demonstrating that the un-squared $L$ lower bound in Appendix E (line 974) fails strictly under all standing assumptions, while the repaired $L^2$ bound holds.

## Theorem & Lemma Correspondence

| Source Reference | Lean Declaration | Module |
| --- | --- | --- |
| Eq. (1), Eq. (3) | `decoupledRisk`, `performativeRisk`, `decoupledGrad` | `Defs.lean` |
| Definition 1 (Eq. (5)) | `IsDeltaSPS`, `IsExactSPS` | `Defs.lean` |
| Remark L223 & Eq. (4) | `isPerformativeStable_of_isExactSPS_of_strongConvex` | `Defs.lean` |
| Remark L226 (asymmetric Jacobian) | `not_exists_potential_asymmetric_jac` | `GreedyDeployment.lean` |
| Assumptions A1, A2, W1, W2, C1, C2, A3 | `HasSmoothBoundedBelowLoss`, `HasGradVarianceBound`, `Performative.IsEpsilonSensitive`, `HasLipschitzLossInData`, `IsTVSensitive`, `HasBoundedLoss`, `HasBoundedGrad` | `Defs.lean` |
| Lemma 1 | `condExp_one_step_descent` | `Defs.lean` |
| Lemma 2 | `abs_decoupledRisk_sub_le_of_w1` | `Defs.lean` |
| Lemma 3 | `abs_decoupledRisk_sub_le_of_tv` | `Defs.lean` |
| Remark L379 ($W_1 / \delta_{\mathrm{TV}} / \chi^2$ chain) | `wassersteinEDist_le_diam_mul_tvDist`, `diam_mul_tvDist_le_half_diam_mul_sqrt_chiSqDiv` | `Defs.lean` |
| Eq. (2) & Section 3 Lyapunov decomposition | `IsSGDGDStep`, `IsSGDGDTrajectory`, `integral_one_step_lyapunov_le` | `GreedyDeployment.lean` |
| Theorem 1 | `sgdgd_convergence_of_lip`, `sgdgd_convergence_w1`, `sgdgd_convergence_tv` | `GreedyDeployment.lean` |
| Corollary 1 | `sgdgd_const_step_of_lip`, `sgdgd_const_step_w1`, `sgdgd_const_step_tv` | `GreedyDeployment.lean` |
| Remark L470 ($\sigma_0 = \sigma_1 = 0$ $\mathcal{O}(\epsilon^2)$-SPS) | `sgdgd_const_step_deterministic` | `GreedyDeployment.lean` |
| Remark L474 (arbitrary $\epsilon \ge 0$) | `sgdgd_arbitrary_sensitivity_regime` | `GreedyDeployment.lean` |
| Section 4 lazy deployment & Appendix E epoch descent | `IsLazyDeploymentTrajectory`, `inner_loop_descent`, `lazy_epoch_descent_of_risk_lip` | `LazyDeployment.lean` |
| Appendix E L974–L985 (repaired $L^2 G^2$ bound) | `sum_inner_grad_norm_sq_ge` | `LazyDeployment.lean` |
| Theorem 2 (repaired) | `lazyDeployment_avg_grad_sq_le_of_risk_lip`, `lazyDeployment_prod_rate_of_risk_lip`, `lazyDeployment_prod_rate_of_w1`, `lazyDeployment_prod_rate_of_tv`, `lazyDeployment_stopping_rate_of_w1`, `lazyDeployment_stopping_rate_of_tv` | `LazyDeployment.lean` |
| Section 5 sigmoid loss (nonconvex witness) | `exists_nonconvex_sgdgd_witness` | `GreedyDeployment.lean` |
| Appendix E L974 counterexample | `appendixE_line974_counterexample` | `ErrataCounterexample.lean` |

## Scope

- Every theorem and lemma in `Papers/arxiv_2405_17922/` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- Section 5 and Appendix F report empirical PyTorch training/test trajectories (`s1-*.pdf`, `s2-*.pdf`) on synthetic data and the UCI `spambase` dataset; their analytical sigmoid loss setup (Section 5) is formalized via `exists_nonconvex_sgdgd_witness`, while empirical plots and benchmark runs are outside the scope of mathematical theorem formalization.
- One minor exponent slip in Appendix E (line 974) propagating to Theorem 2 (line 547) is documented and repaired; see `## Formalization Notes`.
