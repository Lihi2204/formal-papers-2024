# Is All Learning (Natural) Gradient Descent?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lucas Shoji, Kenta Suzuki, and Leo Kozachkov, *Is All Learning (Natural) Gradient Descent?* (`arXiv:2409.16422v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in Lucas Shoji, Kenta Suzuki, and Leo Kozachkov, *Is All Learning (Natural) Gradient Descent?* (`arXiv:2409.16422v1`, `main.tex`), together with compiling Lean 4 counterexamples on genuine Euclidean, matrix, smooth-loss, and probability-space carriers and sharp amended theorems in [`Errata.lean`](Papers/arxiv_2409_16422/Errata.lean) and [`Spectrum.lean`](Papers/arxiv_2409_16422/Spectrum.lean).

---

### 1. Orthogonal-Complement Characterization of the One-Parameter Metric Family

- **Source location**: `arXiv:2409.16422v1`, Section 2.1, Eq. (8), line 214.
- **Note**: For the one-parameter family
  $$M = \frac{1}{y^\top g} y y^\top + \alpha \left(I - \frac{g g^\top}{g^\top g}\right) \qquad (\alpha > 0),$$
  line 214 states: *"These are exactly the matrices $M$ which acts as the scalar $\alpha$ on the orthogonal complement of the span of $g$ and $y$."* When $D \ge 3$ and $y, g$ are linearly independent (with $y^\top g > 0$), $\mathrm{span}\{g, y\}$ has dimension $2$ and $\{g, y\}^\perp$ has dimension $D - 2$, whereas the equation $M g = y$ only fixes the action of $M$ on the $1$-dimensional subspace $\mathbb{R} g$. Consequently, requiring $M$ to act as $\alpha I$ on $\{g, y\}^\perp$ leaves a $1$-dimensional degree of freedom on $\mathrm{span}\{g, y\} \cap g^\perp$.
- **Lean counterexample**: `Papers.arxiv_2409_16422.erratum_oneParam_orthogonal_complement_nonunique` ([`Errata.lean`](Papers/arxiv_2409_16422/Errata.lean)). In $D = 3$ with $g = (1, 0, 0)^\top$, $y = (1, 1, 0)^\top$, and $\alpha = 2$, the matrix
  $$M = \begin{pmatrix} 1 & 1 & 0 \\ 1 & 2 & 0 \\ 0 & 0 & 2 \end{pmatrix}$$
  is symmetric positive definite, satisfies $M g = y$, and acts as $2 I$ on $\{g, y\}^\perp = \mathrm{span}\{e_3\}$, yet $M_{2,2} = 2 \ne 3 = (\mathrm{oneParamMetric}\ y\ g\ 2)_{2,2}$.
- **Formalization**: `Papers.arxiv_2409_16422.eq_oneParamMetric_iff` ([`Errata.lean`](Papers/arxiv_2409_16422/Errata.lean)). Given $y^\top g > 0$ and $M g = y$, $M$ belongs to the one-parameter family (`oneParamMetric y g α`) if and only if $M - \frac{1}{y^\top g} y y^\top$ acts as scalar multiplication by $\alpha$ on $g^\perp$.

---

### 2. Parallel Equality Attainment in Extremal Eigenvalue Bounds

- **Source location**: `arXiv:2409.16422v1`, Section 2.1, lines 227–232; Appendix A, Proposition 2 (lines 548–564) and Proposition 3 (lines 565–581).
- **Note**: For any symmetric positive-definite matrix $M$ with $M g = y$ and $y^\top g > 0$, lines 228 and 231 and the two Appendix A propositions assert strict inequalities
  $$\lambda_{\min}(M) < \frac{\|y\|}{\|g\|}\cos(\psi), \qquad \lambda_{\max}(M) > \frac{\|y\|}{\|g\|\cos(\psi)},$$
  arguing in lines 560 and 577 that equality cannot be attained because $g$ and $y$ are not eigenvectors of $M$. When $y$ and $g$ are positively parallel ($y = c g$ with $c > 0$, so $\psi = 0$ and $\cos\psi = 1$), $M g = y = c g$ implies that $g$ and $y$ *are* eigenvectors of $M$, and equality is attained. (In addition, line 575 writes $\lambda_{\max}(M) \le y^\top y / (y^\top M^{-1} y)$ with $\le$ in place of $\ge$.)
- **Lean counterexamples**: `Papers.arxiv_2409_16422.erratum_parallel_minEigenvalue_eq` and `Papers.arxiv_2409_16422.erratum_parallel_maxEigenvalue_eq` ([`Errata.lean`](Papers/arxiv_2409_16422/Errata.lean)). In $D = 2$ with $g = y = e_1$, $M_1 = \mathrm{gammaMetric}\ y\ g\ 2 \succ 0$ satisfies $M_1 g = y$ and $\lambda_{\min}(M_1) = 1 = (\|y\|/\|g\|)\cos\psi$, while $M_2 = \mathrm{gammaMetric}\ y\ g\ (1/2) \succ 0$ satisfies $M_2 g = y$ and $\lambda_{\max}(M_2) = 1 = \|y\|/(\|g\|\cos\psi)$.
- **Formalization**: `Papers.arxiv_2409_16422.minEigenvalue_le_norm_div_mul_cos_angle`, `Papers.arxiv_2409_16422.norm_div_mul_cos_angle_le_maxEigenvalue`, `Papers.arxiv_2409_16422.forall_posDef_minEigenvalue_lt_iff_not_parallel`, and `Papers.arxiv_2409_16422.forall_posDef_maxEigenvalue_gt_iff_not_parallel` ([`Spectrum.lean`](Papers/arxiv_2409_16422/Spectrum.lean)). The non-strict inequalities hold unconditionally for all $y^\top g > 0$, and the strict inequalities hold for every symmetric positive-definite $M$ with $M g = y$ if and only if $y$ and $g$ are not parallel.

---

### 3. Non-Convex Discrete-Time Weyl Step-Size Threshold

- **Source location**: `arXiv:2409.16422v1`, Section 2.2, Small Learning Rate Regime, lines 325–331.
- **Note**: In the non-convex case where $\lambda_{\min}(H) = -h$ ($h > 0$), lines 328–331 combine Weyl's inequality $\lambda_{\min}(\bar{M} + \eta H) \ge \lambda_{\min}(\bar{M}) + \eta \lambda_{\min}(H)$ with the step-size condition
  $$\eta < \frac{1}{h} \frac{\|\bar{y}\|}{\|g\|}\cos(\bar{\psi}).$$
  Because $\frac{\|\bar{y}\|}{\|g\|}\cos(\bar{\psi})$ is an *upper* bound on $\lambda_{\min}(\bar{M})$ rather than a lower bound (see Item 2 above), $\eta < \frac{1}{h}\frac{\|\bar{y}\|}{\|g\|}\cos(\bar{\psi})$ does not imply $\eta < \lambda_{\min}(\bar{M}) / h$ and fails to guarantee $\bar{M} + \eta H \succ 0$. (Line 325 also writes $\bar{M} + H$ twice where $\bar{M} + \eta H$ is intended.)
- **Lean counterexamples**: `Papers.arxiv_2409_16422.erratum_weyl_step_size_not_posDef` and `Papers.arxiv_2409_16422.erratum_weyl_step_size_quadratic_loss` ([`Errata.lean`](Papers/arxiv_2409_16422/Errata.lean)). For the smooth quadratic loss $\mathcal{L}(x) = -\frac{1}{4} x_0 - x_1 - x_0^2 - x_1^2$ at $\theta_t = 0$ with $g = (1, 0)^\top$, $\eta = 3/4$, and $H = \frac{1}{2}\nabla^2\mathcal{L} = -I_2$ ($h = 1$), we have $\mathcal{L}(\theta_t + \eta g) < \mathcal{L}(\theta_t)$, $\bar{y} = -\nabla\mathcal{L}(0) - \eta H g = (1, 1)^\top$, and $\bar{M} = \mathrm{gammaMetric}\ \bar{y}\ g\ 1 = \begin{pmatrix} 1 & 1 \\ 1 & 3 \end{pmatrix} \succ 0$. The paper's bound gives $\frac{1}{h}\frac{\|\bar{y}\|}{\|g\|}\cos(\bar{\psi}) = 1 > \frac{3}{4} = \eta$, yet $\bar{M} + \eta H = \begin{pmatrix} 1/4 & 1 \\ 1 & 9/4 \end{pmatrix}$ is indefinite (with quadratic form $-3/4 < 0$ at $(-2, 1)^\top$).
- **Formalization**: `Papers.arxiv_2409_16422.posDef_add_smul_of_lt_minEigenvalue_div` ([`Errata.lean`](Papers/arxiv_2409_16422/Errata.lean)) and `Papers.arxiv_2409_16422.posDef_add_smul_hessian_of_lt_minEigenvalue_div` ([`DiscreteTime.lean`](Papers/arxiv_2409_16422/DiscreteTime.lean)). Assuming $\bar{M} \succ 0$, $H = H^\top$, $\lambda_{\min}(H) = -h < 0$, and $0 < \eta < \lambda_{\min}(\bar{M}) / h$, Weyl's inequality yields $\bar{M} + \eta H \succ 0$.

---

### 4. Stochastic Metric Denominator, Orthogonality Condition, and Eq. (20) Sign

- **Source location**: `arXiv:2409.16422v1`, Section 2.2, Stochastic Learning Rules, lines 346–361, Eqs. (19) and (20).
- **Discrepancies**:
  1. **Sample-expectation product sign (lines 346–350)**: Effective learning on average is defined on line 347 as $\langle \mathcal{L}(\theta_{t+1}) - \mathcal{L}(\theta_t) \rangle < 0$, and line 349 defines $\bar{M} = \frac{\langle \bar{y} \rangle \langle \bar{y} \rangle^\top}{\langle g \rangle^\top \langle \bar{y} \rangle} + \sum_{i=1}^{D-1} u_i u_i^\top$, which requires $\langle g \rangle^\top \langle \bar{y} \rangle > 0$ for positive definiteness. However, $\langle \mathcal{L}(\theta_{t+1}) - \mathcal{L}(\theta_t) \rangle = -\eta \langle g^\top \bar{y} \rangle < 0$ only implies $\langle g^\top \bar{y} \rangle > 0$; because $\bar{y}$ depends on the random update $g$ for non-quadratic losses, $\langle g \rangle^\top \langle \bar{y} \rangle$ can be strictly negative.
  2. **Orthogonality case (line 355)**: Line 355 states that when $\langle H g \rangle^\top \langle g \rangle = 0$, $\bar{M}$ already works as a metric. Because $\bar{M}\langle g \rangle = -\nabla\mathcal{L}(\theta_t) - \eta\langle H g \rangle$ (line 353), $\bar{M}\langle g \rangle = -\nabla\mathcal{L}(\theta_t)$ holds if and only if $\langle H g \rangle = 0$, not merely $\langle H g \rangle^\top \langle g \rangle = 0$.
  3. **Missing minus sign in Eq. (20) (line 361)**: Eq. (20) writes $\langle g \rangle = M^{-1}\nabla\mathcal{L}(\theta_t)$ without a minus sign; from $M\langle g \rangle = \bar{M}\langle g \rangle + \eta\langle H g \rangle = -\nabla\mathcal{L}(\theta_t)$, the identity is $\langle g \rangle = -M^{-1}\nabla\mathcal{L}(\theta_t)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2409_16422.erratum_stochastic_expectation_inner_nonpos` ([`Errata.lean`](Papers/arxiv_2409_16422/Errata.lean)): for $\mathcal{L}(x) = x_0^3$ in $D = 1$ at $\theta_t = 0$, $\eta = 1$, and a distribution with $g = -2$ (probability $1/5$) and $g = 1$ (probability $4/5$) using the continuous discrete gradient $\bar{\nabla}\mathcal{L}(x, y) = x_0^2 + x_0 y_0 + y_0^2$, the average loss change is $-4/5 < 0$, yet $\langle g \rangle^\top \langle \bar{y} \rangle = -16/25 < 0$ and $\bar{M}$ is negative definite.
  - `Papers.arxiv_2409_16422.erratum_stochastic_orth_insufficient` ([`Errata.lean`](Papers/arxiv_2409_16422/Errata.lean)): in $D = 2$ for $\mathcal{L}(x) = -x_0 + x_0 x_1$ at $\theta_t = 0$, $g = (1, 0)^\top$, $\eta = 1$, and $H = \begin{pmatrix} 0 & 1/2 \\ 1/2 & 0 \end{pmatrix}$, we have $\mathcal{L}(\theta_t + g) < \mathcal{L}(\theta_t)$, $\langle H g \rangle^\top g = 0$, and $\bar{M} \succ 0$, yet $\bar{M} g \ne -\nabla\mathcal{L}(\theta_t)$ and $g \ne -\bar{M}^{-1}\nabla\mathcal{L}(\theta_t)$.
  - `Papers.arxiv_2409_16422.erratum_stochastic_sign_counterexample` ([`Errata.lean`](Papers/arxiv_2409_16422/Errata.lean)): in $D = 1$ for $\mathcal{L}(x) = \frac{1}{2} x_0^2$ at $\theta_t = 1$ with $g = -1$ and $\eta = 1/2$, $M \succ 0$ satisfies $g = -M^{-1}\nabla\mathcal{L}(\theta_t)$ and $M^{-1}\nabla\mathcal{L}(\theta_t) \ne g$.
- **Adjusted formulations**: `Papers.arxiv_2409_16422.stochastic_naturalGradient_repaired` ([`Errata.lean`](Papers/arxiv_2409_16422/Errata.lean)) and `Papers.arxiv_2409_16422.expected_update_eq_neg_inv_stochasticMetric` ([`DiscreteTime.lean`](Papers/arxiv_2409_16422/DiscreteTime.lean)) establish $\langle g \rangle = -M^{-1}\nabla\mathcal{L}(\theta_t)$ under the explicit hypotheses $0 < \langle \langle \bar{y} \rangle, \langle g \rangle \rangle$ and $\langle \langle H g \rangle, \langle g \rangle \rangle \ne 0$.

---

### 5. Small-`η` Positive Definiteness of the Stochastic Metric

- **Source location**: `arXiv:2409.16422v1`, Section 2.2, lines 357–363, Eq. (19).
- **Note**: Lines 362–363 claim that $M = \bar{M} + \eta \frac{\langle H g \rangle \langle H g \rangle^\top}{\langle H g \rangle^\top \langle g \rangle}$ is always positive definite for sufficiently small $\eta > 0$ because the second term can be made arbitrarily small as $\eta \to 0$. Since $H = \frac{1}{2}\nabla^2\mathcal{L}(\theta_t + \lambda \eta g)$ depends on $\eta$ for non-quadratic smooth losses, when $\langle H(\eta) g \rangle^\top \langle g \rangle$ is negative and of order $O(\eta)$ while the component of $\langle H(\eta) g \rangle$ orthogonal to $\langle g \rangle$ is $\Theta(1)$, the scalar prefactor $\eta / (\langle H(\eta) g \rangle^\top \langle g \rangle)$ is $\Theta(1)$ and negative. The rank-one term therefore does not vanish as $\eta \to 0^+$ and can destroy positive definiteness of $M$ for every $\eta \in (0, \eta_0)$.
- **Lean counterexample**: `Papers.arxiv_2409_16422.half_fderiv_gradient_cubic_eq` and `Papers.arxiv_2409_16422.erratum_stochastic_rankOne_not_posDef` ([`Errata.lean`](Papers/arxiv_2409_16422/Errata.lean)). For the smooth cubic loss $\mathcal{L}(x) = -x_0 + 2 x_0 x_1 - \frac{1}{3} x_0^3$ at $\theta_t = 0$ with $g = (1, 0)^\top$, for *every* $\eta \in (0, 1/2)$, effective learning $\mathcal{L}(\eta g) < \mathcal{L}(0)$ holds and $H_\eta = \frac{1}{2}\nabla^2\mathcal{L}(\frac{1}{3}\eta g) = \begin{pmatrix} -\eta/3 & 1 \\ 1 & 0 \end{pmatrix}$ gives the exact second-order Taylor expansion with $\langle H_\eta g, g \rangle = -\eta/3 < 0$ and $\langle \bar{y}_\eta, g \rangle = 1 + \eta^2/3 > 0$, yet $\eta / \langle H_\eta g, g \rangle = -3$ and $e_2^\top M_\eta e_2 < 2 - 3 = -1 < 0$, so $M_\eta$ is not positive definite for any $\eta \in (0, 1/2)$.
- **Adjusted formulations**:
  - `Papers.arxiv_2409_16422.posDef_stochasticMetric_of_inner_pos` ([`Errata.lean`](Papers/arxiv_2409_16422/Errata.lean)) and `Papers.arxiv_2409_16422.exists_pos_forall_Ioo_stochastic_posDef_of_inner_pos` ([`DiscreteTime.lean`](Papers/arxiv_2409_16422/DiscreteTime.lean)): when $0 < \langle \langle H g \rangle, \langle g \rangle \rangle$, the rank-one term is positive semidefinite and $M$ is positive definite for all $\eta > 0$ with $\bar{M}(\eta) \succ 0$.
  - `Papers.arxiv_2409_16422.posDef_stochasticMetric_of_norm_sq_lt` ([`Errata.lean`](Papers/arxiv_2409_16422/Errata.lean)) and `Papers.arxiv_2409_16422.exists_pos_forall_Ioo_stochastic_posDef` ([`DiscreteTime.lean`](Papers/arxiv_2409_16422/DiscreteTime.lean)): whenever $\bar{M} \succ 0$, $\langle \langle H g \rangle, \langle g \rangle \rangle \ne 0$, and $\eta \|\langle H g \rangle\|^2 < \lvert\langle \langle H g \rangle, \langle g \rangle \rangle\rvert \lambda_{\min}(\bar{M})$ (for instance when $H$ is $\eta$-independent with $\langle \langle H g \rangle, \langle g \rangle \rangle \ne 0$), $M$ is positive definite.

## Source & Attribution

- **Title**: *Is All Learning (Natural) Gradient Descent?*
- **Author(s)**: Lucas Shoji, Kenta Suzuki, Leo Kozachkov
- **Copyright**: Copyright © 2024 Lucas Shoji, Kenta Suzuki, Leo Kozachkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16422 (`arXiv:2409.16422v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All theorems, definitions, and counterexamples are formalized in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2409_16422`, exported by [`Papers/arxiv_2409_16422.lean`](Papers/arxiv_2409_16422/).

The formalization covers all mathematical definitions, theorems, propositions, lemmas, and analytical models in `main.tex` (`arXiv:2409.16422v1`):

1. **Windowed Average Loss & Steepest Descent (Section 1)**:
   - Continuous-time and discrete-time windowed average losses (`continuousAvgLoss`, `discreteAvgLoss`) and monotonicity under net improvement over a window $m$ (`deriv_continuousAvgLoss_neg`, `discreteAvgLoss_succ_lt`).
   - Instantaneous loss decrease along natural gradient flow $\dot{\theta} = -M^{-1}\nabla\mathcal{L}$ (`deriv_comp_naturalGradient_le`, `deriv_comp_naturalGradient_neg`).
   - Steepest-descent characterization of $-M^{-1}\nabla\mathcal{L}$ over the metric unit sphere $\{d : \langle d, M d\rangle = 1\}$ and unit ball $\{d : \langle d, M d\rangle \le 1\}$ (`isMinOn_inner_sphere_naturalGradient`, `eq_steepestDescentDirection_of_isMinOn_inner_sphere`, `isMinOn_inner_ball_naturalGradient`, `eq_smul_steepestDescentDirection_of_isMinOn_inner_ball`).
2. **Canonical Metrics, Spectrum, and Global Optimality (Section 2.1 & Appendix A)**:
   - Explicit rank-one plus orthogonal-subspace metric construction `metricFromBasis` (`posDef_metricFromBasis`, `toEuclideanLin_metricFromBasis_self`, `inv_toEuclideanLin_metricFromBasis_self`).
   - **Canonical Form Theorem**: every symmetric positive-definite matrix $M$ with $M g = y$ and $\langle y, g\rangle > 0$ decomposes as $\frac{1}{\langle y, g\rangle} y y^\top + \sum_{i=1}^{D-1} u_i u_i^\top$ for a basis $\{u_i\}$ of $g^\perp$ (`posDef_on_orthogonal_sub`, `exists_basis_orthogonal_eq_metricFromBasis`).
   - Exact eigenvalues of the one-parameter family `gammaMetric y g γ` (`eigenvalues₀_gammaMetric_zero`, `eigenvalues₀_gammaMetric_last`, `eigenvalues₀_gammaMetric_middle`, `maxEigenvalue_gammaMetric`, `minEigenvalue_gammaMetric`).
   - **Global Condition-Number Optimality**: quadratic-form uniqueness lemmas (`eq_or_eq_neg_of_forall_isSymm_inner_eq`, `exists_smul_add_of_forall_isSymm_ker_inner_eq`) and proof that $\gamma = 1$ achieves the minimum condition number $\kappa(M) = \frac{1 + \lvert\sin\psi\rvert}{1 - \lvert\sin\psi\rvert}$ across all positive-definite matrices satisfying $M g = y$ (`le_condNum_of_posDef_toEuclideanLin_eq`, `condNum_gammaMetric_one_le`).
   - Extremal eigenvalue bounds $\lambda_{\min}(M) \le \frac{\|y\|}{\|g\|}\cos\psi$ and $\lambda_{\max}(M) \ge \frac{\|y\|}{\|g\|\cos\psi}$, asymptotic limits as $\gamma \to \infty$ and $\gamma \to 0^+$, and necessary and sufficient conditions for strict inequality (`forall_posDef_minEigenvalue_lt_iff_not_parallel`, `forall_posDef_maxEigenvalue_gt_iff_not_parallel`).
   - Orthogonal-angle spectral asymptotics as $\cos\psi \to 0^+$ (`tendsto_minEigenvalue_gammaMetric_zero_of_cos_tendsto_zero`, `tendsto_maxEigenvalue_gammaMetric_atTop_of_cos_tendsto_zero`) and time-varying loss extension $\dot{v} = (\dot{\theta}, 1)$ (`hasDerivAt_timeVaryingLoss`, `exists_posDef_timeVaryingLoss`).
3. **Discrete-Time & Stochastic Learning Rules (Section 2.2)**:
   - Multivariable Taylor's theorem with Lagrange remainder (`exists_taylor_hessian_eq`) and discrete gradients (`IsDiscreteGradient`, canonical segment-integral `avgDiscreteGradient`).
   - Exact discrete-gradient metric representation $\theta_{t+1} = \theta_t - \eta \bar{M}^{-1}\bar{\nabla}\mathcal{L}(\theta_t, \theta_{t+1})$ (`exists_posDef_discrete_metric`).
   - Small learning-rate natural gradient representation via the Hessian discrete gradient `hessianDiscreteGradient` in both convex (`posDef_add_smul_hessian_of_posSemidef`) and non-convex Weyl step-size regimes (`posDef_add_smul_hessian_of_lt_minEigenvalue_div`, `exists_pos_forall_Ioo_discrete_naturalGradient`), plus the $\eta \to 0^+$ continuous-time limit (`tendsto_inv_gammaMetric_add_smul_hessian_zero`, `tendsto_discrete_naturalGradient_zero`).
   - Stochastic discrete-time learning rules (`smul_integral_update_eq`, `integral_loss_sub_eq_neg_mul`, `stochasticMetric`, `expected_update_eq_neg_inv_stochasticMetric`, `exists_pos_forall_Ioo_stochastic_posDef`, `exists_pos_forall_Ioo_stochastic_posDef_of_inner_pos`).
4. **Applications & Witnesses (Section 3.1)**:
   - Stable LTI systems $\dot{\theta} = A\theta$ with quadratic Lyapunov loss $\mathcal{L}(\theta) = \theta^\top P\theta$ (`exists_posDef_lti_naturalGradient`, `exists_posDef_lti_naturalGradient_of_hurwitzStable`), Schwarz-symmetry obstruction showing asymmetric $A$ cannot be a Euclidean gradient (`not_gradient_of_not_isSymm`), and a concrete $2 \times 2$ asymmetric Hurwitz witness (`ltiWitness_not_gradient_and_naturalGradient`).
   - Two-layer linear Feedback Alignment versus Backpropagation (`hasGradientAt_twoLayerLinearLoss`, `inner_neg_bpGrad_faUpdate_pos`, `exists_posDef_fa_naturalGradient`, `faUpdate_ne_neg_bpGrad_of_ne`, `fa_witness_fin_two`).
   - *Scope note*: Empirical MNIST training curves and numerical plots in Figure 3 of Section 3.1 are computational experiments rather than formal mathematical statements and are not formalized.

## Module Map

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. (3)–(5), Fig. 1) | [`ContinuousTime.lean`](Papers/arxiv_2409_16422/ContinuousTime.lean) | `continuousAvgLoss`, `discreteAvgLoss`, `deriv_comp_naturalGradient_le`, `isMinOn_inner_sphere_naturalGradient` |
| Section 2.1 (Eq. (6), Canonical Form, Eq. (8), Time-Varying Loss) | [`ContinuousTime.lean`](Papers/arxiv_2409_16422/ContinuousTime.lean) | `metricFromBasis`, `exists_basis_orthogonal_eq_metricFromBasis`, `oneParamMetric`, `gammaMetric`, `exists_posDef_timeVaryingLoss` |
| Section 2.1 & Appendix A (Lemmas 1–3, Propositions 1–3, Eq. (22)) | [`Spectrum.lean`](Papers/arxiv_2409_16422/Spectrum.lean) | `maxEigenvalue_gammaMetric`, `minEigenvalue_gammaMetric`, `condNum_gammaMetric_one_le`, `forall_posDef_minEigenvalue_lt_iff_not_parallel`, `forall_posDef_maxEigenvalue_gt_iff_not_parallel` |
| Section 2.2 (Theorem 1, Definition 1, Small $\eta$, $\eta \to 0$, Stochastic) | [`DiscreteTime.lean`](Papers/arxiv_2409_16422/DiscreteTime.lean) | `exists_taylor_hessian_eq`, `IsDiscreteGradient`, `avgDiscreteGradient`, `posDef_add_smul_hessian_of_lt_minEigenvalue_div`, `tendsto_discrete_naturalGradient_zero`, `expected_update_eq_neg_inv_stochasticMetric` |
| Section 3.1 (LTI Dynamics Eq. (21), Feedback Alignment) | [`Applications.lean`](Papers/arxiv_2409_16422/Applications.lean) | `exists_posDef_lti_naturalGradient_of_hurwitzStable`, `not_gradient_of_not_isSymm`, `ltiWitness_not_gradient_and_naturalGradient`, `exists_posDef_fa_naturalGradient`, `fa_witness_fin_two` |
| Section 2.1, Section 2.2, Appendix A (Formalization notes & Repairs) | [`Errata.lean`](Papers/arxiv_2409_16422/Errata.lean) | `erratum_oneParam_orthogonal_complement_nonunique`, `eq_oneParamMetric_iff`, `erratum_weyl_step_size_quadratic_loss`, `erratum_stochastic_expectation_inner_nonpos`, `erratum_stochastic_rankOne_not_posDef` |
