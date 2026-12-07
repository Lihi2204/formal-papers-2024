# 3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Chendi Qu, Jianping He, and Xiaoming Duan, *3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems* (`arXiv:2409.10884`).

## Source & Attribution

- **Title**: *3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems*
- **Author(s)**: Chendi Qu, Jianping He, Xiaoming Duan
- **Copyright**: Copyright © 2026 Chendi Qu, Jianping He, Xiaoming Duan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10884 (`arXiv:2409.10884v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and algorithms from `main.tex` (Sections 2–4 and Appendices A–G) are formalized in `Papers/arxiv_2409_10884/` strictly inside `namespace Papers.arxiv_2409_10884`, with zero `sorry`s.

Four minor repairable discrepancies in the source preprint (Corollary 2 / Appendix C, Theorem 2 & Algorithm 2, Lemma 6 / Appendix G, and Proposition 4) are documented in [Formalization Notes](#formalization-notes), each accompanied by a verified counterexample on a genuine carrier and a sharp repaired theorem. Section 5 empirical simulation plots and figures (`pics/*`, omitted from the arXiv source archive) are numerical illustrations rather than mathematical claims and are outside the formal scope.

## Module Overview

Entry point: [`Papers/arxiv_2409_10884.lean`](Papers/arxiv_2409_10884/).

| Module | Paper Coverage | Key Formalized Results |
| --- | --- | --- |
| [`MatrixAlgebra.lean`](Papers/arxiv_2409_10884/MatrixAlgebra.lean) | Preliminaries (§2–§3) | Kronecker products, `vec`/`vech`, duplication matrices, block-diagonal weights `blockDiagWeight` |
| [`SpectralPerturbation.lean`](Papers/arxiv_2409_10884/SpectralPerturbation.lean) | Appendix C background | Weyl singular-value inequalities and Davis–Kahan / Yu–Wang–Samworth subspace perturbation bounds |
| [`BehavioralLTI.lean`](Papers/arxiv_2409_10884/BehavioralLTI.lean) | §2.2, §3.1 (Lemmas 1–3) | LTI trajectories, controllability, observability, `systemLag`, Hankel matrices, Willems' Fundamental Lemma, generalized Fundamental Lemma, and initial-state / future-output uniqueness |
| [`DataEnabledLQ.lean`](Papers/arxiv_2409_10884/DataEnabledLQ.lean) | §2.1, §3.1–§3.2 (Props 1–2, Def 2) | Forward LQ problem, partitioned offline data matrix, model-free data-enabled LQ equivalence, and scaling-invariant set `scalingInvariantSet` ($\Theta$) |
| [`VanillaIOC.lean`](Papers/arxiv_2409_10884/VanillaIOC.lean) | §3.1–§3.2 (Lemma 4, Prop 3, Prob 2) | Data-enabled KKT characterization, vanilla scaling identifiability, and Problem 2 |
| [`SimplifiedIOC.lean`](Papers/arxiv_2409_10884/SimplifiedIOC.lean) | §3.3 (Lemma 5, Thm 1, Cor 1, Prob 3, Alg 1) | Moore–Penrose predictors $(K_p, K_f)$, simplified KKT residual, identifiability, `kktIOCSolutionSet` ($\mathcal{I}_1$) |
| [`NoisySensitivity.lean`](Papers/arxiv_2409_10884/NoisySensitivity.lean) | §3.3, App. C (Prob 4, Cor 2) | Noisy spectrahedron formulation, counterexample `corollary2_literal_bound_counterexample`, sharp bounds `simplifiedPhi_weyl_davis_kahan` and `simplifiedPhi_yu_wang_samworth` |
| [`TerminalLQR.lean`](Papers/arxiv_2409_10884/TerminalLQR.lean) | §3.4 | LQR-IOC extension ($C = I_n, D = 0$) with terminal weight $H$, extended $(T+1)$-length Hankel data, and $(Q, H, R)$ scaling identifiability |
| [`BilevelDomain.lean`](Papers/arxiv_2409_10884/BilevelDomain.lean) | §4.1 domain | Compact PSD constraint set `bilevelParamSet` ($\mathcal{D}$), open cone `posDefParamCone`, and metric-projection API |
| [`BilevelCalculus.lean`](Papers/arxiv_2409_10884/BilevelCalculus.lean) | §4.1 (Prob 5) | Inner minimizer `innerOptInput` ($u^*_\theta$), bilevel objective `bilevelObjective` ($\mathcal{S}$), global-min existence, implicit Jacobian, exact hypergradient `bilevelGrad` |
| [`BilevelSmoothness.lean`](Papers/arxiv_2409_10884/BilevelSmoothness.lean) | App. D (Lemma 7) | Uniform strong convexity / smoothness bounds, exact Ghadimi–Wang constant `ghadimiLipschitzConst`, `norm_bilevelGrad_sub_le_ghadimiLipschitzConst`, smooth descent |
| [`BilevelConvergence.lean`](Papers/arxiv_2409_10884/BilevelConvergence.lean) | §4.1, App. D (Alg 2, Lemma 8, Thm 2) | Inner GD linear convergence and finite termination, `theorem2_boundary_counterexample`, repaired `blo_projected_convergence`, interior recovery `blo_grad_tendsto_zero_of_eventually_interior` |
| [`RiskConsistency.lean`](Papers/arxiv_2409_10884/RiskConsistency.lean) | §4.1–§4.2, App. E (Cor 3, Alg 3) | Empirical/population bilevel risk, strong and in-probability ULLN, `risk_consistency_ae` / `risk_consistency_tendstoInMeasure`, $\delta$-net existence, $O(\delta)$ optimality bound, and $\mathcal{I}_3 \subseteq \Theta$ |
| [`BilevelHessian.lean`](Papers/arxiv_2409_10884/BilevelHessian.lean) | §4.3, App. F–G (Lemma 6) | Second-order Fréchet Hessian `bilevelObjectiveHessian`, Euler identity, `not_posDef_bilevelObjectiveHessian_at_stationary`, repaired PSD condition, Gauss–Newton formula, transverse strict positivity on $\theta_1^\perp$ |
| [`AlgorithmComparison.lean`](Papers/arxiv_2409_10884/AlgorithmComparison.lean) | §4.3, App. G (Prop 4, Table 1) | `bloStationarySet` ($\mathcal{I}_2$), repaired Prop 4 inclusions and minimal-LTI `prop4_needs_upper_bound`, Table 1 taxonomy ($\mathcal{I}_1 \subseteq \Theta$, $\mathcal{I}_1 \subseteq \mathcal{I}_2$, $\mathcal{I}_2 \not\subseteq \Theta$ including identifiable projected-GD witness with nonzero KKT residual), noisy weighted-residual identity and minimal-LTI noisy non-equivalence on compatible constraint sets, $n=2, m=1, p=2$ minimal-LTI joint non-vacuity witness |

## Formalization Notes

The items below record minor repairable discrepancies found in the compiled LaTeX source (`main.tex`) of Chendi Qu, Jianping He, and Xiaoming Duan, *3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems* (`arXiv:2409.10884`). Each discrepancy is verified in Lean 4 under standard Lean axioms by a counterexample on a genuine domain carrier together with a sharp repaired statement.

### 1. Corollary 2 (Sensitivity Analysis) and Appendix C (`main.tex:608–619`, `main.tex:1185–1224`)

- **Compiled claim**: Corollary 2 (`\label{per-ana}`, `main.tex:608–619`) defines the relaxed unit-sphere spectral estimator $\rho(\tilde{\Phi}^p) := \arg\min_{\|\theta\|_2^2 = 1} \|\tilde{\Phi}^p \cdot \theta\|_2^2$ and states that for a perturbation $\Delta$ on $\tilde{\Phi}^p$,
  $$\|\rho(\tilde{\Phi}^p) - \rho(\tilde{\Phi}^p + \Delta)\| \le \frac{\|\Delta^T \tilde{\Phi}^p + (\tilde{\Phi}^p)^T \Delta\|}{|\sigma_1 - \sigma_2|},$$
  where $\sigma_1, \sigma_2$ are the smallest and second smallest *nonzero* singular values of $\tilde{\Phi}^p$, respectively.
- **Discrepancy**: Four factors are omitted or mismatched relative to the standard Davis–Kahan / Yu–Wang–Samworth perturbation inequality:
  1. Right singular vectors are determined only up to sign ($\pm \theta'$), so $\|\theta - \theta'\|_2$ can equal $2$ even when $\Delta = 0$ (choosing $\theta' = -\theta$).
  2. The numerator $\|\Delta^T \tilde{\Phi}^p + (\tilde{\Phi}^p)^T \Delta\|$ drops the quadratic Gram-matrix perturbation term $\Delta^T \Delta$ from $(\tilde{\Phi}^p + \Delta)^T(\tilde{\Phi}^p + \Delta) - (\tilde{\Phi}^p)^T\tilde{\Phi}^p = \Delta^T\tilde{\Phi}^p + (\tilde{\Phi}^p)^T\Delta + \Delta^T\Delta$; in particular, a nonzero perturbation $\Delta$ can satisfy $\Delta^T \tilde{\Phi}^p + (\tilde{\Phi}^p)^T \Delta = 0$ (making the literal right-hand side equal to $0$) while changing the minimizing unit right singular vector so that $\min_{s \in \{\pm 1\}} \|\theta - s\theta'\|_2 > 0$.
  3. The denominator uses $|\sigma_1 - \sigma_2|$ instead of the squared singular-value gap $\sigma_2^2 - \sigma_1^2$ of the Gram matrix $(\tilde{\Phi}^p)^T \tilde{\Phi}^p$ (and omits the Weyl perturbation margin when bounding in terms of unperturbed singular values).
  4. Converting the sine of the principal angle $\sin \angle(\theta, \theta')$ to chord distance $\min_{s \in \{\pm 1\}} \|\theta - s\theta'\|_2$ introduces the sharp factor $\sqrt{2}$.
- **Formal verification**:
  - Counterexample on a minimal $1$D LTI system with persistently exciting data and distinct positive singular values $0 < \sigma_1 < \sigma_2$: `Papers.arxiv_2409_10884.corollary2_literal_bound_counterexample` (`NoisySensitivity.lean`) constructs arbitrarily small perturbations $\Delta \neq 0$ satisfying $\Delta^T \tilde{\Phi}^p + (\tilde{\Phi}^p)^T \Delta = 0$ (so the literal right-hand side vanishes) while $\|\theta - s\theta'\|_2 > 0$ for both signs $s \in \{1, -1\}$.
  - Sharp repaired perturbation bounds: `Papers.arxiv_2409_10884.simplifiedPhi_weyl_davis_kahan` and `Papers.arxiv_2409_10884.simplifiedPhi_yu_wang_samworth` (`NoisySensitivity.lean`), proved from the general spectral perturbation bounds in `SpectralPerturbation.lean`.

### 2. Theorem 2 (Convergence of Algorithm 2) and Algorithm 2 (`main.tex:704–744`, `main.tex:1227–1255`)

- **Compiled claim**: Theorem 2 (`\label{blo-conv}`, `main.tex:738–744`) asserts that the projected-gradient iterates $(\theta_k)$ produced by Algorithm 2 on the compact PSD constraint box $\mathcal{D} = \{\theta : \underline{\varepsilon} I \preceq Q, R \preceq \bar{\varepsilon} I\}$ satisfy $\lim_{k \to \infty} \|\nabla \mathcal{S}(\theta_k)\|_2 = 0$ without an explicit upper step-size restriction on $\alpha$ or an interiority assumption.
- **Discrepancy**:
  1. Because Algorithm 2 projects onto the compact set $\mathcal{D}$, a constrained minimizer (and fixed point of projected gradient descent) can lie on the boundary $\partial \mathcal{D}$ with strictly nonzero Euclidean gradient $\|\nabla \mathcal{S}(\theta_k)\|_2 = c > 0$ for all $k$ (for every $\alpha > 0$, $\beta > 0$, and positive summable $(\epsilon_k)$).
  2. Convergence of the projected gradient descent iterates requires an explicit step-size bound $0 < \alpha < 2 / L_s$, i.e., $\alpha L_s < 2$ (where $L_s$ is the Lemma 7 Lipschitz constant of $\nabla \mathcal{S}$ on $\mathcal{D}$).
  3. In Algorithm 2 (`main.tex:725`), the approximate hypergradient formula omits the factor of $2$ from $\nabla_u \|\tilde{u} - u\|_2^2 = 2(u - \tilde{u})$, which corresponds to absorbing a factor of $2$ into the outer step size $\alpha$.
- **Formal verification**:
  - Counterexample on a controllable and observable $1$D minimal LTI system with persistently exciting offline data and an exact forward-LQ-optimal expert trajectory: `Papers.arxiv_2409_10884.theorem2_boundary_counterexample` (`BilevelConvergence.lean`).
  - Sharp repaired convergence: `Papers.arxiv_2409_10884.blo_projected_convergence` (`BilevelConvergence.lean`) proves that for $0 < \alpha < 2 / L_s$ ($\alpha L_s < 2$) and summable inner tolerances $(\epsilon_k)$, the projected gradient mapping satisfies $\|\mathcal{G}_\alpha(\theta_k)\|_2 \to 0$, $\sum_k \|\theta_{k+1} - \theta_k\|_2^2 < \infty$, and every cluster point $\theta^*$ satisfies the constrained first-order variational inequality $-\nabla \mathcal{S}(\theta^*) \in N_{\mathcal{D}}(\theta^*)$.
  - Interior recovery of the literal conclusion: `Papers.arxiv_2409_10884.blo_grad_tendsto_zero_of_eventually_interior` (`BilevelConvergence.lean`) recovers $\|\nabla \mathcal{S}(\theta_k)\|_2 \to 0$ whenever the iterates stay in the interior of $\mathcal{D}$ (or all cluster points lie in $\mathrm{int}(\mathcal{D})$).

### 3. Lemma 6 (Second-Order Optimality) and Appendix G (`main.tex:808–817`, `main.tex:1325–1326`)

- **Compiled claim**: Lemma 6 (`\label{lem-blo-opt}`, `\eqref{blo-opt-con2}`, `main.tex:815–817`) states that a stationary point $\theta^*$ of the bilevel objective $\mathcal{S}$ satisfies $\nabla^2 \mathcal{S}(\theta^*) \succ 0$, and Appendix G (`main.tex:1326`) writes $P(\theta_1)^T P(\theta_1) \succ 0$ and $\nabla^2 \mathcal{S}(\theta_1) \succ 0$.
- **Discrepancy**: Because the lower-level optimal input $u^*_\theta$ and the upper-level objective $\mathcal{S}(\theta) = \|\tilde{u} - u^*_\theta\|_2^2$ are positively homogeneous of degree $0$ ($\mathcal{S}(\alpha \theta) = \mathcal{S}(\theta)$ for all $\alpha > 0$), Euler's identity yields $\nabla^2 \mathcal{S}(\theta)\,\theta = -\nabla \mathcal{S}(\theta)$ throughout the positive-definite cone. At every stationary point $\theta^*$ ($\nabla \mathcal{S}(\theta^*) = 0$), the nonzero radial vector $\theta^*$ satisfies $\nabla^2 \mathcal{S}(\theta^*)\,\theta^* = 0$, so strict positive definiteness $\nabla^2 \mathcal{S}(\theta^*) \succ 0$ never holds whenever $p > 0$ or $m > 0$.
- **Formal verification**:
  - Euler identity and universal disproof: `Papers.arxiv_2409_10884.bilevelObjectiveHessian_self_eq_neg_grad`, `Papers.arxiv_2409_10884.bilevelObjectiveHessian_self_eq_zero_of_grad_eq_zero`, and `Papers.arxiv_2409_10884.not_posDef_bilevelObjectiveHessian_at_stationary` (`BilevelHessian.lean`).
  - Sharp repairs: `Papers.arxiv_2409_10884.isLocalMin_implies_grad_eq_zero_and_hessian_nonneg` proves $\nabla^2 \mathcal{S}(\theta^*) \succeq 0$ at every interior local minimizer; `Papers.arxiv_2409_10884.bilevelObjectiveHessian_at_zeroResidual` gives the exact Gauss–Newton Hessian formula at zero-residual points; and `Papers.arxiv_2409_10884.bilevelObjectiveHessian_transverse_pos_of_identifiable` proves that under the identifiability rank condition $\dim \ker \tilde{\Phi} = 1$, $\ker(\nabla^2 \mathcal{S}(\theta_1)) = \mathbb{R}\theta_1$ and $\nabla^2 \mathcal{S}(\theta_1)$ is strictly positive definite on the transverse subspace $\theta_1^\perp$.

### 4. Proposition 4 (Connection between Algorithms) (`main.tex:824–826`, `main.tex:1309–1332`)

- **Compiled claim**: Proposition 4 (`\label{connect}`, `main.tex:824–826`) states that if $\underline{\varepsilon} \le 1$, then every solution $\theta_1 \in \mathcal{I}_1$ of Problem 3 (`kktIOCSolutionSet`) belongs to the bilevel solution set $\mathcal{I}_2$ over $\mathcal{D} = \{\theta : \underline{\varepsilon} I \preceq Q, R \preceq \bar{\varepsilon} I\}$.
- **Discrepancy**: Feasibility in Problem 3 imposes $I \preceq \mathrm{diag}(Q_1, R_1) \preceq \kappa_1 I$, so $\underline{\varepsilon} \le 1$ guarantees the lower bound $\underline{\varepsilon} I \preceq Q_1, R_1$ but does not ensure the upper bound $Q_1, R_1 \preceq \bar{\varepsilon} I$ unless $\bar{\varepsilon} \ge \lambda_{\max}(Q_1), \lambda_{\max}(R_1)$ (or $\theta_1$ is positively rescaled by $\underline{\varepsilon}$ when $\kappa_1 \le \bar{\varepsilon}/\underline{\varepsilon}$).
- **Formal verification**:
  - Counterexample on a controllable and observable $n = 2, m = 1, p = 2$ minimal LTI system with persistently exciting offline data, an exact forward-LQ-optimal expert trajectory, full identifiability ($\dim \ker \tilde{\Phi} = 1$), and $0 < \underline{\varepsilon} \le 1 < \bar{\varepsilon} < \lambda_{\max}(Q_1)$: `Papers.arxiv_2409_10884.prop4_needs_upper_bound` (`AlgorithmComparison.lean`).
  - Sharp repaired inclusions: `Papers.arxiv_2409_10884.kktIOCSolutionSet_subset_bloStationarySet` (under $Q_1, R_1 \preceq \bar{\varepsilon} I$) and `Papers.arxiv_2409_10884.kktIOCSolutionSet_rescaled_mem_bloStationarySet` (rescaling $\underline{\varepsilon} \cdot \theta_1 \in \mathcal{I}_2$ whenever $\kappa_1 \le \bar{\varepsilon}/\underline{\varepsilon}$), both in `AlgorithmComparison.lean`.
