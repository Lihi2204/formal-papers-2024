# MicroAdam: Accurate Adaptive Optimization with Low Space Overhead and Provable Convergence (`arXiv:2405.15593v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, assumptions, intermediate lemmas, convergence theorems, and subspace error-feedback analysis of `arXiv:2405.15593v2`, verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems.

## Formalization Notes

All main-body results of `arXiv:2405.15593v2` (`MicroAdam_CameraReady.tex`) — Algorithms 1–3, the optimizer-state memory analysis (§3.2 and Appendix D), Lemma 1, Theorem 1 (`\label{TheoremNonconvexShort}` and `\label{TheoremNonconvex}`), Theorem 2 (`\label{TheoremPLShort}` and `\label{TheoremPL}`), all intermediate Lemmas 2–7 in Appendix E.1, and the GaLore error-feedback subspace analysis in Appendix F — hold as stated and are formalized directly under standard Lean axioms.

In the supplementary decoupled weight-decay analysis for MicroAdamW in **Appendix E.4** (`\subsection{Non-convex Analysis with Weight Decay}`, `MicroAdam_CameraReady.tex`, lines 1412–1647 of `arXiv:2405.15593v2`), which adapts lemmas from P. Zhou, X. Xie, Z. Lin, and S. Yan, *"Towards understanding convergence and generalization of AdamW"*, IEEE TPAMI, 2024 (`doi:10.1109/TPAMI.2024.3382294`, cited as `\citet{10480574}`), four auxiliary/main inequalities exhibit statement discrepancies due to a flipped momentum-parameter convention and omitted weight-decay drift terms. Each discrepancy is paired below with a compiling counterexample on `EuclideanSpace ℝ (Fin 2)` in [`WeightDecayCounterexamples.lean`](Papers/arxiv_2405_15593/WeightDecayCounterexamples.lean) (satisfying all standing smoothness, compression, oracle, and positive decoupled weight-decay assumptions $0 < \lambda$, $0 < \eta \lambda < 1$) and a sharp amended theorem in [`WeightDecayConvergence.lean`](Papers/arxiv_2405_15593/WeightDecayConvergence.lean).

---

### 1. Momentum-Tracking Lemma (`arXiv:2405.15593v2`, Appendix E.4, lines 1432–1470)

- **Printed statement (`MicroAdam_CameraReady.tex`, lines 1432–1438)**: For Algorithm 4, which updates the first moment via $m_t = \beta_1 m_{t-1} + (1 - \beta_1)\tilde{g}_t$ (line 1422), the first unnumbered lemma in Appendix E.4 states
  $$\mathbb{E}\bigl[\|m_t - \nabla f(\theta_t)\|^2\bigr] \le \left(1 - \frac{\beta_1}{2}\right)\mathbb{E}\bigl[\|m_{t-1} - \nabla f(\theta_{t-1})\|^2\bigr] + \frac{2}{\beta_1} L^2 \mathbb{E}\bigl[\|\theta_t - \theta_{t-1}\|^2\bigr] + \beta_1 \mathbb{E}\bigl[\|\nabla f(\theta_t) - \tilde{g}_t\|^2\bigr].$$
- **Source of discrepancy**: Line 1443 of the proof substitutes the reversed convex combination $(1 - \beta_1)m_{t-1} + \beta_1 \tilde{g}_t$ (matching the notation $\alpha_1 = 1 - \beta_1$ used in Zhou et al., IEEE TPAMI 2024) in place of Algorithm 4's rule $m_t = \beta_1 m_{t-1} + (1 - \beta_1)\tilde{g}_t$. In the standard regime where $\beta_1$ is close to $1$ (e.g. $\beta_1 = 0.9$), $m_t$ decays toward $\nabla f(\theta_t)$ at rate $1 - \beta_1 = 0.1$ per step rather than $\beta_1 = 0.9$.
- **Counterexample**: `Papers.arxiv_2405_15593.not_microAdamW_momentum_lemma_as_printed` on `EuclideanSpace ℝ (Fin 2)` with smooth non-convex $f(x) = (1 - \cos x_0) + (1 - \cos x_1)$, deterministic Top-1 compression ($q = 1/\sqrt{2}$), exact error feedback ($\omega = 0$), $\beta_1 = \beta_2 = 9/10$, $\epsilon = 1$, $\lambda = 1$, $\eta = 1/1000$, and $\theta_1 = (\pi/2, 0)$ at step $t = 2$.
- **Formalized statement**: `Papers.arxiv_2405_15593.microAdamW_expected_momentum_diff_sq_le`, replacing $\beta_1$ in the contraction/Young coefficients by $\alpha_1 = 1 - \beta_1 \in (0, 1]$.

---

### 2. Regularized-Objective Descent Lemma (`arXiv:2405.15593v2`, Appendix E.4, lines 1557–1577)

- **Printed statement (`MicroAdam_CameraReady.tex`, lines 1557–1577, citing `\citet{10480574}`)**: Defines $\widetilde{f}(\theta_t) = f(\theta_t) + \lambda_t \|\theta_t\|_{\widehat{v}_t}^2$ with $\lambda_0 = 0$ and $\lambda_t = \frac{\lambda}{2}\sum_{i=1}^t \bigl(\frac{1 - q}{2}\bigr)^i$ for $t > 0$, assumes $c_1 \le \|\widehat{v}_t\|_\infty < c_2$ without an upper step-size bound on $\eta_t$, and claims
  $$\widetilde{f}(\theta_t) \le \widetilde{f}(\theta_{t-1}) + \frac{\eta_t}{2 c_1}\|\nabla f(\theta_{t-1}) - m_{t-1}\|^2 - \frac{\eta_t}{2 c_2}\|\nabla \widetilde{f}(\theta_{t-1})\|^2 - \frac{\eta_t}{4 c_2}\|u_{t-1}\|^2.$$
- **Source of discrepancy**:
  1. Because $\lambda_t = \frac{\lambda}{2}\sum_{i=1}^t \bigl(\frac{1 - q}{2}\bigr)^i$ is strictly increasing in $t$ ($\lambda_0 = 0 < \lambda_1 < \lambda_2 < \dots$), evaluating $\widetilde{f}$ at the updated weight $\lambda_t$ introduces a positive jump $(\lambda_t - \lambda_{t-1})\|\theta_t\|_{\widehat{v}_t}^2$ (and preconditioner drift $\lambda_{t-1}(\|\theta_t\|_{\widehat{v}_t}^2 - \|\theta_t\|_{\widehat{v}_{t-1}}^2)$) not offset by $\widetilde{f}(\theta_{t-1})$.
  2. The condition $c_1 \le \|\widehat{v}_t\|_\infty = \max_i \widehat{v}_{t,i}$ bounds only the largest coordinate of $\widehat{v}_t$ from below rather than every coordinate $\widehat{v}_{t,i} \ge c_1$, and one-step $(L + \lambda c_2)$-smoothness descent requires the step-size bound $\eta_t \le c_1^2 / (2 (L + \lambda c_2) c_2)$.
- **Counterexample**: `Papers.arxiv_2405_15593.not_microAdamW_lyapunov_lemma_as_printed` along an actual step-$1$-to-$2$ trajectory $(\theta_1, \theta_2)$ of Algorithm 4 on `EuclideanSpace ℝ (Fin 2)` with smooth non-convex $f(x) = \frac{1}{1000}((1 - \cos x_0) + (1 - \cos x_1))$, Top-1 compression ($q = 1/\sqrt{2}$), exact error feedback ($\omega = 0$, $(1 + \omega)q < 1$), $\beta_1 = \beta_2 = 9/10$, $\epsilon = 1$, $c_1 = 1$, $c_2 = 2$, $\lambda = 1$, $\eta = 1/100 \le c_1^2 / (2(L + \lambda c_2)c_2)$, and $\theta_1 = (2\pi, 0)$.
- **Formalized statement**: `Papers.arxiv_2405_15593.microAdamW_regObjective_descent`, proving exact one-step descent on the step-frozen regularized objective $f_{\mathrm{reg}}(\theta) = f(\theta) + \frac{\lambda}{2}\|\theta\|_{\widehat{v}}^2$ under coordinatewise bounds $c_1 \le \widehat{v}_i \le c_2$ and $\eta \le c_1^2 / (2(L + \lambda c_2)c_2)$.

---

### 3. Preconditioner $\ell^\infty$ Ratio Lemma (`arXiv:2405.15593v2`, Appendix E.4, lines 1579–1585)

- **Printed statement (`MicroAdam_CameraReady.tex`, lines 1579–1585, citing `\citet{10480574}`)**: Assumes $c_{s,\infty} \le \|\tilde{g}_t\|_\infty \le c_\infty$ and claims that for all $p \in (0, 1)$,
  $$\left\|\frac{(v_t + \epsilon)^p}{(v_{t+1} + \epsilon)^p}\right\|_\infty \in [1 - \mu, 1 + \mu], \qquad \mu = \frac{\beta_2 c_\infty^2}{c_{s,\infty}^2 + \epsilon}$$
  (alongside a missing `$\le$` sign in `$\|v_t + \epsilon\|_\infty c_\infty^2 + \epsilon$` on line 1582).
- **Source of discrepancy**: First, a vector norm lower bound $\|\tilde{g}_t\|_\infty \ge c_{s,\infty}$ allows individual coordinates $\tilde{g}_{t,i}$ to vanish (specifically under Top-$k$ sparsification, which zeroes $d - k$ coordinates at each step!), so $v_{t+1,i} = \beta_2 v_{t,i}$ can shrink by a factor of $\beta_2$ while $\mu \to 0$ as $\beta_2 \to 0$. Second, in the update $v_{t+1,i} = \beta_2 v_{t,i} + (1 - \beta_2)\tilde{g}_{t+1,i}^2$, the single-step increment weight is $1 - \beta_2$ rather than $\beta_2$ (matching Zhou et al.'s reversed moment-parameter convention).
- **Counterexample**: `Papers.arxiv_2405_15593.not_microAdamW_ratio_lemma_as_printed` on `EuclideanSpace ℝ (Fin 2)` with smooth non-convex $f(x) = 2(1 - \cos x_0) + \frac{3}{2}(1 - \cos x_1)$, exact gradient oracle $\nabla f$, Top-1 compression ($q = 1/\sqrt{2}$), exact error feedback ($\omega = 0$, $(1 + \omega)q < 1$), $\lambda = 1$, $\eta = 1/10000$, $\beta_1 = 1/2$, $\beta_2 = 1/20$, $\epsilon = 1$, and $p = 1/2$ starting from $\theta_1 = (\pi/2, \pi/2)$.
- **Formalized statement**: `Papers.arxiv_2405_15593.microAdamW_linfty_and_ratio_bounds`, proving $\|m_t\|_\infty \le c_\infty$, $\|v_t + \epsilon\|_\infty \le c_\infty^2 + \epsilon$, and the coordinatewise ratio bounds under entrywise lower bounds $c_s \le |\tilde{g}_{\tau,i}|$ with factor $1 - \beta_2$.

---

### 4. MicroAdamW Non-Convex Convergence Theorem (`arXiv:2405.15593v2`, Appendix E.4, lines 1591–1638)

- **Printed statement (`MicroAdam_CameraReady.tex`, lines 1591–1599)**: Under Assumptions 1–5 with $\Psi_t = \widetilde{f}(\theta_t) + \frac{\eta_t}{2 c_1 \beta_1}\mathbb{E}[\|m_t - \nabla f(\theta_t)\|^2]$ and $\eta_t = \eta \le \frac{\beta_1 c_1}{2 L}\sqrt{\frac{c_1}{2 c_2}}$, claims
  $$\frac{1}{T}\sum_{t=1}^T \|\nabla \widetilde{f}(\theta_{t-1})\|^2 \le \frac{2 c_2}{\eta T}\Psi^0 + \frac{c_2}{c_1}\left(9\left(1 + \frac{(1+\omega)^2 q^2}{(1 - (1+\omega)q)^2}\right)G^2 + 6 G^2 + 3\sigma^2\right).$$
- **Source of discrepancy**: Combines Discrepancies 1 and 2 above (using $\beta_1$ in place of $\alpha_1 = 1 - \beta_1$, evaluating $\Psi^0$ at $\lambda_0 = 0$ against positive $\lambda_t$ along later steps, omitting the lower bound $f^*$ on $\Psi_T$, omitting expectations on random $\widetilde{f}(\theta_t)$ and $\|\nabla \widetilde{f}(\theta_{t-1})\|^2$, and omitting the preconditioner drift $\frac{\lambda}{2}(\|\theta_{t+1}\|_{\widehat{v}_{t+1}}^2 - \|\theta_{t+1}\|_{\widehat{v}_t}^2)$ when $\widehat{v}_t$ evolves across steps under $\lambda > 0$).
- **Counterexample**: `Papers.arxiv_2405_15593.not_microAdamW_theorem_as_printed` along genuine stepped iterates $(\theta_1, \theta_2)$ of Algorithm 4 ($\theta_1 = (2\pi, 0)$ stepping to $\theta_2 = (19\pi/10, 0)$) on `EuclideanSpace ℝ (Fin 2)` with nonnegative smooth non-convex $f(x) = \frac{1}{1000}((1 - \cos x_0) + (1 - \cos x_1))$ ($f^* = 0$), Top-1 compression ($q = 1/\sqrt{2}$), $\omega = 0$ ($(1 + \omega)q < 1$), $\beta_1 = \beta_2 = 9/10$, $\epsilon = 1$, $c_1 = 1$, $c_2 = 2$, $\lambda = 1$, $\eta = 1/20$, and $T = 2$, giving a counterexample to the bound in expectation.
- **Amended theorems**:
  - `Papers.arxiv_2405_15593.microAdamW_regObjective_nonconvex_convergence`: exact telescoped regularized-gradient bound for all $\lambda \ge 0$ with $\alpha_1 = 1 - \beta_1$, lower bound $f^*$, and explicit preconditioner-drift sum.
  - `Papers.arxiv_2405_15593.microAdamW_positive_weight_decay_convergence`: uniform horizon-independent drift control for $\lambda > 0$ and $\eta \lambda \le 1$ via `microAdamW_norm_theta_le` ($\|\theta_t\| \le R = \max(\|\theta_1\|, B_m / (\lambda c_1))$), accompanied by the 4D non-vacuity witness `exists_microAdamW_positive_weight_decay_instance`.
  - `Papers.arxiv_2405_15593.microAdamW_nonconvex_convergence`: exact drift-free corollary at $\lambda = 0$.

---

### Minor Typographical Notes (Handled Transparently)

1. **Zero-vector convention in Lemma 1 (`\label{lem:quant}`, `MicroAdam_CameraReady.tex`, line 458)**: The ratio $(\Delta - \delta) / \sqrt{\Delta^2 + \delta^2}$ evaluates to $0/0$ when $x = 0$ ($\Delta = \delta = 0$), where the quantizer step size is $u = 0$ and $\hat{x} = x = 0$ identically (`randQuant_of_vecMin_eq_vecMax`, `randQuant_zero`). Formalized both in unconditional cleared-denominator form for all $x \in \mathbb{R}^d$ (`norm_randQuant_sub_mul_sqrt_le`) and in guarded ratio/uniform-bound form (`lemma_quant`, `isUnbiasedErrorCompressor_randQuant`).
2. **Intermediate algebra display in Appendix E.3 (`\label{TheoremPL}`, `MicroAdam_CameraReady.tex`, line 1394)**: Substituting $\eta = \frac{\epsilon}{4 L C_0}$ into $\bigl(1 - \frac{\eta \mu}{C_0}\bigr)^T$ yields $\bigl(1 - \frac{\epsilon \mu}{4 L C_0^2}\bigr)^T$ (line 1394 omits the square on $C_0$ before taking the $\max$ bound, which does not appear in the final headline rate `\label{TheoremPLShort}`). Both the sharp $\max$-form (`microAdam_pl_convergence_tuned_max`, retaining $C_0^2$) and the headline rate (`microAdam_pl_convergence_tuned`) are formalized.
3. **Upper composition index in Appendix F (`\label{appendix:EF-GaLore}`, `MicroAdam_CameraReady.tex`, line 1663)**: In the displayed formula for $a_{kT} = \mathrm{proj}_{L_{kT}}(g_{kT} + e_{kT-1})$, the inner composition upper limit is written $\overset{t}{\circ}$ for $t = kT - 1$; formalized with exact upper index $kT - 1$ in `gaLoreEF_unloading_at_update`.

## Source & Attribution

- **Title**: *MicroAdam: Accurate Adaptive Optimization with Low Space Overhead and Provable Convergence*
- **Author(s)**: Ionut-Vlad Modoranu, Mher Safaryan, Grigory Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh
- **Copyright**: Copyright © 2024 Ionut-Vlad Modoranu, Mher Safaryan, Grigory Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15593 (`arXiv:2405.15593v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axiom footprint**: Verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Namespace**: Every declaration is isolated inside `namespace Papers.arxiv_2405_15593` and exported via [`Papers/arxiv_2405_15593.lean`](Papers/arxiv_2405_15593/).
- **Canonical carriers**: State vectors and gradients live on `EuclideanSpace ℝ (Fin d)` with Fréchet gradients `gradient f`, smoothness and Polyak–Łojasiewicz dominance bridged to `TauCeti.HasLipschitzGrad` and `TauCeti.IsPolyakLojasiewicz`, compression operators bridged to `Optimization.IsDetContractiveCompressor` and `Optimization.IsUnbiasedCompressor`, matrix low-rank SVD compression on `Matrix (Fin d) (Fin d) ℝ` (`Matrix.truncatedSVD`), GaLore learning subspaces on `Submodule ℝ (EuclideanSpace ℝ (Fin d))` (`Submodule.starProjection`), and stochastic execution trajectories on the countable product probability space `MeasureTheory.Measure.infinitePi` (with symmetric Bernoulli oracle noise on `Optimization.fairCoinMeasure`).
- **Main-body & appendix coverage**:
  - **Sections 3 & 4.1 + Appendix D**: Practical sliding-window MicroAdam (Algorithms 1 & 2), optimizer-state memory footprint formulas and exact window threshold $m_{\max} = 37.5$, Top-$k$ coordinate sparsification contraction $q = \sqrt{1 - k/d}$, rank-$R$ truncated SVD contraction $q = \sqrt{1 - R/d}$, and $b$-bit randomized rounding quantization unbiasedness and Euclidean error bound (Lemma 1).
  - **Section 4.2 + Appendices E.1–E.2**: Analytical MicroAdam (Algorithm 3), Assumptions 1–5, all six intermediate moving-average, error-feedback, AMSGrad second-moment, and preconditioner-difference bounds (Lemmas 2–7), virtual iterate recurrences ($\theta'_t, x_t$), fixed-step and tuned-step smooth non-convex convergence theorems, Comp-AMS ($\omega = 0$) specialization, and a 4D smooth non-convex non-vacuity witness.
  - **Section 4.3 + Appendix E.3**: Assumption 6 (Polyak–Łojasiewicz inequality `\label{ass:PL}`, bridged to `TauCeti.IsPolyakLojasiewicz`), fixed-step and tuned-step PL convergence theorems, and 4D deterministic and positive-variance horizon witnesses.
  - **Appendix E.4**: MicroAdamW with decoupled weight decay (Algorithm 4), error-feedback and compressed-gradient bounds, uniform iterate contraction under positive weight decay, repaired momentum-tracking, regularized-descent, $\ell^\infty$ ratio, and convergence theorems, a 4D positive-weight-decay witness, and four 2D counterexamples documented in `## Formalization Notes`.
  - **Appendix F**: Analytical characterization of error feedback applied to GaLore, proving orthogonal error accumulation under a fixed subspace, block-collapsed projection compositions under $T$-periodic subspace updates, and all-at-once error unloading at subspace-switch steps.
  - **Empirical sections (not formalized)**: Empirical benchmark tables, hyperparameter grids, and GPU training curves in Section 5 and Appendices A–C contain no mathematical theorems or proofs.

## Module Architecture

| Module | Source Coverage (`MicroAdam_CameraReady.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2405_15593/Basic.lean) | §4.1–§4.3 Assumptions 1–3, 6 & constants | `IsContractiveGradCompressor`, `IsUnbiasedErrorCompressor`, `IsSmoothLowerBounded`, `IsPLCondition`, `isPolyakLojasiewicz_iff_lowerBounded_and_isPLCondition`, `qOmega`, `constC0`, `constC1`, `constC2` |
| [`Trajectory.lean`](Papers/arxiv_2405_15593/Trajectory.lean) | §4.1 Algorithm 3 & Appendix E virtual iterates | `MicroAdamSample`, `microAdamMeasure`, `microAdamCore`, `microAdamTheta`, `microAdamError`, `microAdamM`, `microAdamVHat`, `microAdamThetaPrime`, `microAdamXVirt` |
| [`Defs.lean`](Papers/arxiv_2405_15593/Defs.lean) | §4.2 Assumptions 4–5 & Fubini orthogonality | `IsUnbiasedBoundedGrad`, `IsUnbiasedBoundedGradOn`, `HasBoundedGradVariance`, `HasBoundedGradVarianceOn`, `integral_inner_prefix_grad_eq`, `integral_inner_step_zeta_eq_zero` |
| [`PracticalAlgorithm.lean`](Papers/arxiv_2405_15593/PracticalAlgorithm.lean) | §3 Algorithms 1–2, §3.2 & App. D memory, §4.1 Top-$k$ & SVD | `detQuant`, `detDequant`, `adamStats`, `microAdamPracticalStep`, `memMicroAdam_lt_memAdamW8_iff`, `isContractiveGradCompressor_topK`, `frobenius_norm_truncatedSVD_sub_le_sqrt`, `isDetContractiveCompressor_truncatedSVD` |
| [`RandomizedQuantization.lean`](Papers/arxiv_2405_15593/RandomizedQuantization.lean) | §4.1 & App. E.1 Lemma 1 | `Uniform01`, `uniform01Measure`, `randQuant`, `integral_randQuant`, `norm_randQuant_sub_mul_sqrt_le`, `lemma_quant`, `isUnbiasedErrorCompressor_randQuant` |
| [`Lemmas.lean`](Papers/arxiv_2405_15593/Lemmas.lean) | Appendix E.1 Lemmas 2–7 & `\label{var-decomp}` | `norm_microAdamMPrime_le`, `sum_integral_norm_microAdamMPrime_sq_le`, `norm_microAdamError_sq_le`, `integral_norm_microAdamError_succ_sq_le`, `norm_microAdamZeta_le`, `norm_microAdamBigZ_le`, `sum_integral_norm_microAdamBigE_sq_le`, `microAdamVHat_apply_le`, `sum_l1Norm_microAdamDiagDiff_le`, `sum_norm_microAdamDiagDiff_sq_le` |
| [`VirtualIterates.lean`](Papers/arxiv_2405_15593/VirtualIterates.lean) | Appendices E.2–E.3 virtual-iterate smoothness | `microAdamThetaPrime_succ`, `microAdamXVirt_succ`, `norm_microAdamXVirt_sub_theta_le`, `integral_f_xVirt_succ_sub_le` |
| [`Nonconvex.lean`](Papers/arxiv_2405_15593/Nonconvex.lean) | §4.2 & Appendix E.2 | `microAdam_nonconvex_convergence`, `microAdam_nonconvex_convergence_tuned_max`, `microAdam_nonconvex_convergence_tuned`, `microAdam_nonconvex_compAMS`, `exists_microAdam_nonconvex_instance` |
| [`PLConvergence.lean`](Papers/arxiv_2405_15593/PLConvergence.lean) | §4.3 & Appendix E.3 | `microAdam_pl_convergence`, `microAdam_pl_convergence_tuned_max`, `microAdam_pl_convergence_tuned`, `exists_microAdam_pl_global_instance`, `exists_microAdam_pl_stochastic_on_instance` |
| [`WeightDecay.lean`](Papers/arxiv_2405_15593/WeightDecay.lean) | Appendix E.4 Algorithm 4 & `\label{lemma:e_t}` | `microAdamWCore`, `IsUnbiasedBoundedGradWOn`, `HasBoundedGradVarianceWOn`, `microAdamW_expected_error_sq_le`, `microAdamW_expected_grad_sub_compGrad_sq_le`, `microAdamW_expected_compGrad_sq_le`, `microAdamW_norm_theta_le` |
| [`WeightDecayConvergence.lean`](Papers/arxiv_2405_15593/WeightDecayConvergence.lean) | Appendix E.4 repaired convergence theorems | `microAdamW_regObjective_descent`, `microAdamW_linfty_and_ratio_bounds`, `microAdamW_expected_momentum_diff_sq_le`, `microAdamW_regObjective_nonconvex_convergence`, `microAdamW_positive_weight_decay_convergence`, `microAdamW_nonconvex_convergence`, `exists_microAdamW_positive_weight_decay_instance` |
| [`WeightDecayCounterexamples.lean`](Papers/arxiv_2405_15593/WeightDecayCounterexamples.lean) | Appendix E.4 statement counterexamples | `not_microAdamW_momentum_lemma_as_printed`, `not_microAdamW_lyapunov_lemma_as_printed`, `not_microAdamW_ratio_lemma_as_printed`, `not_microAdamW_theorem_as_printed` |
| [`GaLore.lean`](Papers/arxiv_2405_15593/GaLore.lean) | Appendix F | `gaLoreEFStep`, `gaLoreEFErrorSeq`, `gaLoreEFErrorSeq_const_eq_sum`, `gaLoreEFErrorSeq_eq_sum_block_compOrthProj`, `gaLoreEF_discard_between_updates`, `gaLoreEF_unloading_at_update`, `exists_gaLoreEF_nonzero_unloading` |
