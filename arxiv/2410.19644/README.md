# Improving Stochastic Cubic Newton with Momentum (`arXiv:2410.19644`)

Lean 4 formalization of *Improving Stochastic Cubic Newton with Momentum* by El Mahdi Chayti,
Nikita Doikov, and Martin Jaggi (`arXiv:2410.19644`, dated 2025-06-26).

All formalized theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

Source: El Mahdi Chayti, Nikita Doikov, and Martin Jaggi, *Improving Stochastic Cubic Newton with
Momentum* (`arXiv:2410.19644`, compiled `main.tex`, dated
2025-06-26).

Each item below records a discrepancy found in the compiled TeX source together with its compiling
Lean counterexample in `Papers/arxiv_2410_19644/ErrataCounterexamples.lean` and the repaired
statement proved in this formalization.

### 1. Curvature Scaling in the Approximate Second-Order Local Minimum Equivalence

- **Location**: Section 2 (`main.tex`, lines 571–590).
- **Note**: The source states that $\mu_c(x) \le \varepsilon^{3/2}$, where
  $\mu_c(x) := \max(\|\nabla f(x)\|^{3/2}, -\lambda_{\min}(\nabla^2 f(x))^3 / c^{3/2})$, implies
  $\lambda_{\min}(\nabla^2 f(x)) \ge -c\sqrt{\varepsilon}$. Unwrapping
  $-\lambda_{\min}(\nabla^2 f(x))^3 / c^{3/2} \le \varepsilon^{3/2}$ yields
  $\lambda_{\min}(\nabla^2 f(x)) \ge -\sqrt{c\varepsilon}$ rather than $-c\sqrt{\varepsilon}$.
- **Counterexample**: `Papers.arxiv_2410_19644.counterexample_accuracyMeasure_local_min` (with
  $f(x) = -x^2 / 4$ on $\mathbb{R}^1$, $c = 1/4$, $\varepsilon = 1$, giving $\mu_c(0) = 1 \le 1$
  while $\lambda_{\min}(\nabla^2 f(0)) = -1/2 < -1/4 = -c\sqrt{\varepsilon}$).
- **Formalized statement**: `Papers.arxiv_2410_19644.accuracyMeasure_le_iff_isSecondOrderStationary`
  in `Papers/arxiv_2410_19644/Defs.lean` establishes the exact equivalence with
  `TauCeti.IsSecondOrderStationary f c ε x` (curvature bound $-\sqrt{c\varepsilon}$).

### 2. Unconditional Variance Term in the Matrix Martingale Moment Lemma

- **Location**: Appendix B, Lemma `\label{lyapMatr}` (`main.tex`, lines 1090–1097).
- **Note**: For a matrix martingale difference sequence ("weakly independent" random
  self-adjoint matrices with $\mathbb{E}[Y_i \mid \mathcal{F}_{i-1}] = 0$), replacing the
  predictable quadratic variation $W_N = \sum_{i=1}^N \mathbb{E}[Y_i^2 \mid \mathcal{F}_{i-1}]$ by
  the unconditional sum $\sum_{i=1}^N \mathbb{E}[Y_i^2]$ does not bound
  $(\mathbb{E}[\|\sum_{i=1}^N Y_i\|^q])^{1/q}$ in general. When an $\mathcal{F}_0$-measurable rare
  Bernoulli gate of probability $p = m^{-6}$ activates $N = m^2$ independent Rademacher multiples of
  $I_2$, the unconditional variance scales as $p N = m^{-4}$ while the $L^3$ moment scales as
  $p^{1/3} \sqrt{N} = m^{-1}$.
- **Counterexample**: `Papers.arxiv_2410_19644.counterexample_lyapMatr_martingale` (for $q = 3$,
  $2 \times 2$ symmetric matrices, and every $r \ge \max(3, 2\log 2)$).
- **Formalized statement**: `MeasureTheory.integral_norm_sum_rpow_le_of_matrixFreedman`,
  `MeasureTheory.rpow_inv_integral_norm_sum_rpow_le_of_matrixFreedman`, and
  `MeasureTheory.integral_norm_sum_cube_le_of_matrixFreedman` in
  `PaperLib/Probability/Martingale/MatrixMoments.lean` prove the sharp $L^q$ ($q \ge 2$) and
  $L^3$ Rosenthal moment bounds under an almost-sure upper bound on `matrixPredictableQuadVar` and
  uniform almost-sure increment norm bound $R$.

### 3. Dimension Factor, Cubic Expansion, and Initial Moment in the Hessian Momentum Bound

- **Location**: Appendix C.2 (`main.tex`, lines 1217–1294).
- **Discrepancies**:
  1. Setting $r = 2 \log d$ (lines 1224, 1269) violates the requirement $r \ge q = 3$ for
     $d \le 4$; at $d = 1$ we have $r = 2 \log 1 = 0$, which makes $\tilde{\sigma}_h^3(\beta) = 0$
     even under unit-variance Rademacher Hessian noise.
  2. Line 1280 expands $(2\sqrt{er/\beta}\,\sigma_h + 4 er\,\delta_h)^3$ as
     $8(er\beta)^{3/2}\sigma_h^3 + 16(er\beta)^3\delta_h^3$, omitting the convexity factor $4$ from
     $(a + b)^3 \le 4(a^3 + b^3)$ and evaluating $4^3 = 64$ as $16$.
  3. Line 1291 drops the prefactor $9$ on $\beta^{3/2}\tilde{\sigma}_h^3(\beta)$ carried from
     line 1286, and line 1268 deduces $\mathbb{E}\|\mathbf{N}_0\|^3 \le \sigma_{h,0}^3$ from a
     second-moment assumption $\mathbb{E}\|\mathbf{N}_0\|^2 \le \sigma_{h,0}^2$ (which does not
     control the third moment in general).
- **Counterexamples**: `Papers.arxiv_2410_19644.counterexample_hessBound_dim_one` and
  `Papers.arxiv_2410_19644.counterexample_hessBound_cube_expansion`.
- **Formalized statement**: `Papers.arxiv_2410_19644.hb_hess_momentum_step_bound` and
  `Papers.arxiv_2410_19644.hb_hess_momentum_bound` in `Papers/arxiv_2410_19644/MomentumBounds.lean`
  use $r_d := \max(3, 2\log d)$ (`hessDimFactor`), absorb all numerical factors cleanly into
  `hessEffCubeVar d σ_h δ_h β = 144 r_d^{3/2} σ_h^3 + 512 r_d^3 β^{3/2} δ_h^3`, and assume the
  initial cubic moment bound $\mathbb{E}\|\mathbf{N}_0\|^3 \le \sigma_{h,0}^3$.

### 4. Optimized-$M$ Exponents in the Nonconvex Rate

- **Location**: Section 3.2 (`\eqref{NCVrate}`, line 897) and Appendix C.3 (`main.tex`,
  lines 1379–1385).
- **Discrepancies**:
  1. Balancing $\sqrt{M} F_0 / T$ against $L^{3/2} \tilde{\sigma}_h^3 / M^3$ gives
     $M^{7/2} = L^{3/2} \tilde{\sigma}_h^3 T / F_0$, so the third branch of $M$ on line 1379
     should carry $\tilde{\sigma}_h(T)^{6/7}$ rather than $\tilde{\sigma}_h(T)^{3/7}$.
  2. Substituting the fourth branch $M_4 = a_h^{9/10}\sigma_h^{3/2} T^{1/5} / \sqrt{F_0}$ into
     $\sqrt{M} F_0 / T$ yields $F_0^{3/4}$ rather than $F_0^{1/2}$ (lines 897 and 1384).
- **Counterexample**: `Papers.arxiv_2410_19644.counterexample_ncv_optM_F0_exponent` (both for
  $\sqrt{M} F_0 / T$ directly and for $\mathbb{E}[\mu_M(x_1)]$ on the one-dimensional quadratic
  $f(x) = \|x\|^2 / 2$ with exact cubic steps and unit-variance symmetric initial Hessian noise).
- **Formalized statement**: `Papers.arxiv_2410_19644.nonconvex_convergence_rate_opt_M` in
  `Papers/arxiv_2410_19644/NonconvexRates.lean` (with `ncvOptM` using the $6/7$ exponent and the
  repaired $F_0^{3/4}$ scaling).

### 5. Sign of $a_t$, Index Range, and $M$-Schedule in the Convex Analysis

- **Location**: Section 3.3 (Theorem `\label{ConvTH}`, lines 934–944) and Appendix C.4 (`main.tex`,
  lines 1456–1475).
- **Discrepancies**:
  1. Line 1459 bounds $\sum_{t=0}^{T-1} (-a_t) / (2 F_t \sqrt{F_{t+1}}) \ge
     -(2\varepsilon^{3/2})^{-1} \sum_{t=0}^{T-1} a_t$ using $F_t \ge \varepsilon$. This inequality
     reverses whenever $a_t < 0$, which occurs in the paper's definition of $a_t$ (line 1428)
     whenever the cubic step term $M r_t^3 / 72$ dominates the noise terms. Furthermore, the abstract
     recurrence $F_t - F_{t+1} \ge C F_{t+1}^{3/2} - a_t$ with $\sum_{t=0}^{T-1} a_t \le 0$ does
     not imply $\min_{0 \le t < T} F_t = \mathcal{O}(M D^3 / T^2 + F_0 e^{-T/3})$ without a
     nonnegativity assumption on $a_t$.
  2. Line 1458 requires $F_T \ge \varepsilon$, so $\varepsilon$ should be taken as
     $\min_{0 \le t \le T} F_t$ rather than $\min_{0 \le t \le T-1} F_t$ (and line 1458 writes
     $1/F_T - 1/F_0$ for $1/\sqrt{F_T} - 1/\sqrt{F_0}$).
  3. Line 1472 omits the factor $T^{2/3}$ in the third branch of $M$
     ($L^{1/3}\tilde{\sigma}_h^{2/3} T^{2/3} / D^{2/3}$), without which the term
     $L D \tilde{\sigma}_h^2 / M^2$ does not decay with $T$.
- **Counterexamples**:
  - `Papers.arxiv_2410_19644.counterexample_convex_line1459_negative_at`
  - `Papers.arxiv_2410_19644.counterexample_convex_recurrence_without_nonneg_at`
  - `Papers.arxiv_2410_19644.counterexample_convex_optM_missing_T_branch`
- **Amended statements**: `Papers/arxiv_2410_19644/ConvexRecurrence.lean` and
  `Papers/arxiv_2410_19644/ConvexRates.lean` prove both:
  - **Conditional repair** (`convex_recurrence_min_le_of_nonneg`,
    `convex_convergence_rate_of_nonneg`, `convex_convergence_rate_opt_M_of_nonneg`): under
    $\forall t < T,\; 0 \le a_t$ and $\varepsilon = \min_{0 \le t \le T} F_t$ with the repaired
    $T^{2/3}$ factor in `optConvexM`, yielding the exact $T^{-2}$ and $F_0 e^{-T/3}$ rate of
    Theorem 2.
  - **Unconditional repair** (`convex_recurrence_min_le_unconditional`,
    `convex_convergence_rate_unconditional`, `smooth_convex_convergence_rate_unconditional`,
    `convex_convergence_rate_opt_M_unconditional`): via direct telescoping without any sign
    assumption on $a_t$, retaining the exact stochastic noise rates alongside a $T^{-2/3}$
    optimization term.
  (Note also that the iteration complexity remark on line 950 writes $(L D^3 / \varepsilon)^{1/3}$
  for the leading term from $L D^3 / T^2 \le \varepsilon$; `convex_iteration_complexity` proves the
  exact $(L D^3 / \varepsilon)^{1/2}$ dependence.)

### 6. Discrepancies in Appendices A, D, E, and F (SOM, HB, and MVR Momentums)

- **Location**: Appendix A (lines 1033–1040), Appendix D (`\label{sec:SOM}`, lines 1506–1570),
  Appendix E (`\label{sec:HB}`, lines 1583–1647), and Appendix F (`\label{sec:MVR}`,
  lines 1662–1726).
- **Discrepancies**:
  1. **SOM geometric sum and lemma constants (Appendix D, lines 1508, 1532–1539)**: The
     inequality $\sum_{i=0}^{t-1} (1-\alpha)^i (1-\beta)^{t-i} \le
     (1-\beta)(1-\min(\alpha,\beta))^t / \max(\alpha,\beta)$ on line 1535 fails at
     $\alpha = \beta$ (and the preceding line divides by $\alpha - \beta$); lines 1508 and 1539
     also omit $L^3$ and the prefactor $9$ on the Hessian iterate-bias term.
  2. **SOM $\sigma_g$ exponent (Appendix D, lines 1550, 1566, 1568; Appendix A, line 1035)**:
     Substituting $\gamma = M^{3/5}\sigma_h^{4/5}/\sigma_g^{2/5}$ into
     $(\gamma/M)^{3/4}\sigma_g^{3/2}$ yields $\sigma_g^{6/5}\sigma_h^{3/5} / M^{3/10}$ rather than
     $\sigma_g^{9/10}\sigma_h^{3/5} / M^{3/10}$, which gives the optimized-$M$ cross term
     $\sigma_g^{3/4}\sigma_h^{3/8} F_0^{3/8} / T^{3/8}$ rather than $\sigma_g^{9/16}\cdots$.
  3. **HB iterate-bias cancellation and active $\alpha = 1$ initial-noise branch (Appendix E,
     lines 1626, 1634–1642)**: Line 1634 drops the factor $4\sqrt{3}$ on the $r_t^3$ term, so
     $\alpha = 18 L_g \gamma / M$ does not cancel $M^{3/2}/72$ in general; line 1638 omits the
     $\alpha = 1$ branch when bounding $12\sigma_{g,0}^{3/2}/(\alpha T)$; and lines 1626, 1642
     write $M \le L$ where $M \ge L$ is intended.
  4. **MVR variance exponent and parameter formula (Appendix F, lines 1665, 1689–1698, 1710–1712)**:
     Lines 1665 and 1689–1693 write $\alpha^{3/2}\sigma_g^{3/2}$ instead of
     $\alpha^{3/4}\sigma_g^{3/2}$ (line 1708 uses the true $\alpha^{3/4}$ exponent), line 1698
     states the HB formula for $\alpha$ rather than the MVR formula used on line 1711, line 1710
     omits a factor when simplifying $32 \cdot (72 \cdot 32)^{3/4}$, and line 1712 omits the
     active $\alpha = 1$ branch for $\sigma_{g,0}$.
  5. **Balanced Hessian-variance branch of $M$ (Appendices D, E, F, lines 1566, 1646, 1723)**:
     Balancing $\sqrt{M} F_0 / T$ against $\tilde{\sigma}_h^3 / M^{3/2}$ gives
     $M = \tilde{\sigma}_h^{3/2} T^{1/2} / F_0^{1/2}$ rather than
     $\tilde{\sigma}_h^2 T^{1/2} / F_0^{1/2}$ (and line 1566 writes $3157 L$ for $3175 L$).
- **Counterexamples**:
  - `Papers.arxiv_2410_19644.counterexample_som_geom_sum_equal_params`
  - `Papers.arxiv_2410_19644.counterexample_som_sigma_g_exponent`
  - `Papers.arxiv_2410_19644.counterexample_hb_alpha_cancellation`
  - `Papers.arxiv_2410_19644.counterexample_hb_active_alpha_one_init_noise`
  - `Papers.arxiv_2410_19644.counterexample_mvr_alpha_exponent`
  - `Papers.arxiv_2410_19644.counterexample_optM_sigma_h_sq_branch`
- **Amended statements**:
  - `Papers/arxiv_2410_19644/SOMMomentum.lean` (`som_grad_momentum_bound`,
    `som_nonconvex_rate_fixed_M`, `som_nonconvex_rate_opt_M`).
  - `Papers/arxiv_2410_19644/HBMomentum.lean` (`hb_grad_momentum_bound_sharp`,
    `hb_grad_momentum_bound`, `hb_nonconvex_rate_fixed_M`, `hb_nonconvex_rate_opt_M`, using
    $\alpha = \min(1, 40 L_g^{4/5}/(M^{2/5}\sigma_g^{2/5}))$ and keeping both branches in
    `hbEffInitF0`).
  - `Papers/arxiv_2410_19644/MVRMomentum.lean` (`mvr_grad_momentum_bound`,
    `mvr_nonconvex_rate_fixed_M`, `mvr_nonconvex_rate_opt_M`, using the true $\alpha^{3/4}$
    variance scaling, `mvrAlpha`, and both branches in `mvrInitNoise`).

## Source & Attribution

- **Title**: *Improving Stochastic Cubic Newton with Momentum*
- **Author(s)**: El Mahdi Chayti, Nikita Doikov, Martin Jaggi
- **Copyright**: Copyright © 2025 El Mahdi Chayti, Nikita Doikov, Martin Jaggi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.19644 (`arXiv:2410.19644`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

This formalization covers all theoretical definitions, lemmas, propositions, theorems, and
corollaries from Sections 2–3 and Appendices A–F of the compiled LaTeX source (`main.tex`), stated
on canonical Euclidean (`EuclideanSpace ℝ (Fin d)`), real symmetric matrix
(`Matrix (Fin d) (Fin d) ℝ` with `L²` operator norm and Loewner order), smoothness
(`TauCeti.HasLipschitzHessian`, `TauCeti.HasLipschitzGrad`, `TauCeti.IsSecondOrderStationary`),
subdifferential (`TauCeti.subdifferential`), and filtration/martingale (`MeasureTheory.Filtration`,
`MeasureTheory.IsMartingaleDifference`, `MeasureTheory.matrixPredictableQuadVar`) carriers.
Section 4 (empirical logistic regression experiments on A9A and MNIST) is not formalized.

Several source statement and proof-step discrepancies identified during formalization (curvature
scaling in $\mu_c$, matrix martingale predictable quadratic variation, Hessian momentum dimension
factor and cubic expansion, optimized-$M$ exponents, the sign condition on $a_t$ in the convex
telescoping proof, and exponent/constant slips in Appendices D–F) are documented with compiling
counterexamples and amended theorems; see `## Formalization Notes`. In particular, for the convex
case (Theorem 2 / Appendix C.4), both the exact paper rate under $\forall t < T,\; 0 \le a_t$ and
an unconditional convergence rate without any sign assumption on $a_t$ are proved.

## Supporting Library Module

- `PaperLib/Probability/Martingale/MatrixMoments.lean`: $L^q$ ($q \ge 2$) and $L^3$
  Rosenthal-type matrix martingale moment inequalities derived from Tropp's two-sided Matrix
  Freedman inequality (`PaperLib.Probability.Martingale.MatrixFreedman`) and the layer-cake
  formula, together with a nontrivial $2 \times 2$ Pauli-increment witness.

## Section-to-Module Map

| Paper section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2, 3.1, App. B, C.2, C.4, D–F (definitions, models, schedules) | `Papers/arxiv_2410_19644/Defs.lean` | `hessianMatrix`, `cubicModel`, `IsCubicStep`, `IsCompositeCubicStep`, `accuracyMeasure`, `accuracyMeasure_le_iff_isSecondOrderStationary`, `IsITGradMomentum`, `IsHBHessMomentum`, `IsSOMGradMomentum`, `IsHBGradMomentum`, `IsMVRGradMomentum`, `scnmCondition`, `scnmAlpha`, `scnmBeta`, `hessDimFactor`, `hessEffCubeVar` |
| Section 2 (Lemma 1), App. B (Thm. B.1), App. C.1 (affine equivalence), Sec. 3.3 & App. C.4 (composite step & convexity bounds) | `Papers/arxiv_2410_19644/CubicStep.lean` | `IsCubicStep.first_order_opt`, `IsCubicStep.second_order_opt`, `one_step_cubic_newton_progress`, `IsCompositeCubicStep.exists_subgradient_progress`, `convex_composite_subgrad_bound`, `convex_grad_bound`, `affine_momentum_equiv`, `affine_empirical_avg_eq_momentum` |
| Section 2.1 (subsampling bounds), Section 3.1 & App. C.2 (Lemmas 2–3) | `Papers/arxiv_2410_19644/MomentumBounds.lean` | `subsampled_grad_rpow_three_halves_le`, `subsampled_hess_cube_le`, `it_grad_momentum_step_bound`, `it_grad_momentum_bound`, `hb_hess_momentum_step_bound`, `hb_hess_momentum_bound`, `hb_hess_momentum_bound_beta_one` |
| Section 2.1 (baseline), Section 3.2 & App. C.3 (Theorem 1, Corollary 1, optimized-$M$ rate, Table 1 complexity) | `Papers/arxiv_2410_19644/NonconvexRates.lean` | `plain_scn_nonconvex_rate`, `nonconvex_convergence_rate`, `nonconvex_rate_alpha_beta_one`, `nonconvex_convergence_rate_default_params`, `nonconvex_convergence_rate_opt_M`, `nonconvex_iteration_complexity`, `exists_nontrivial_nonconvex_scnm_run` |
| Section 3.3 & App. C.4 (convex recurrence & Theorem 2) | `Papers/arxiv_2410_19644/ConvexRecurrence.lean`, `Papers/arxiv_2410_19644/ConvexRates.lean` | `composite_convex_step_recurrence`, `convex_recurrence_min_le_of_nonneg`, `convex_recurrence_min_le_unconditional`, `convex_convergence_rate_of_nonneg`, `convex_convergence_rate_unconditional`, `smooth_convex_convergence_rate_unconditional`, `convex_convergence_rate_opt_M_of_nonneg`, `convex_convergence_rate_opt_M_unconditional`, `convex_iteration_complexity`, `exists_nontrivial_convex_scnm_run` |
| Appendix A & Appendix D (Second-Order Momentum, SOM) | `Papers/arxiv_2410_19644/SOMMomentum.lean` | `som_grad_momentum_bound`, `som_grad_momentum_bound_beta_one`, `som_nonconvex_rate_fixed_M`, `som_nonconvex_rate_opt_M`, `som_nonconvex_rate_opt_M_zero_init` |
| Section 2.2, Appendix A & Appendix E (Heavy-Ball Momentum, HB) | `Papers/arxiv_2410_19644/HBMomentum.lean` | `hb_grad_bias_perfect_prev`, `hb_grad_momentum_bound_sharp`, `hb_grad_momentum_bound`, `hb_nonconvex_rate_fixed_M`, `hb_nonconvex_rate_opt_M`, `hb_nonconvex_rate_opt_M_zero_init` |
| Appendix A & Appendix F (Momentum-based Variance Reduction, MVR) | `Papers/arxiv_2410_19644/MVRMomentum.lean` | `mvr_grad_momentum_bound`, `mvr_nonconvex_rate_fixed_M`, `mvr_nonconvex_rate_opt_M`, `mvr_nonconvex_rate_opt_M_zero_init` |
| Formalization notes counterexamples | `Papers/arxiv_2410_19644/ErrataCounterexamples.lean` | 14 compiling counterexamples documented in `## Formalization Notes` |
| Umbrella entry point | `Papers/arxiv_2410_19644.lean` | Re-exports all paper modules under `Papers.arxiv_2410_19644` |

## Verification

Build the full paper target and supporting library module:

```bash
lake build PaperLib.Probability.Martingale.MatrixMoments
lake exe runLinter --no-build PaperLib.Probability.Martingale.MatrixMoments
lake exe axioms --module 'Papers.arxiv_2410_19644' PaperLib.Probability.Martingale.MatrixMoments
```
