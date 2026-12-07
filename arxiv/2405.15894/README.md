# Derivatives of Stochastic Gradient Descent in Parametric Optimization (`arXiv:2405.15894`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Derivatives of Stochastic Gradient Descent in parametric optimization*
- **Author(s)**: Franck Iutzeler, Edouard Pauwels, Samuel Vaiter
- **Copyright**: Copyright © 2024 Franck Iutzeler, Edouard Pauwels, Samuel Vaiter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15894 (`arXiv:2405.15894v1`); Advances in Neural Information Processing Systems 37 (NeurIPS 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100% of the theoretical mathematical content** of Sections 2–3 and Appendices A–C of `arXiv:2405.15894v1`, built on canonical shared carriers (`EuclideanSpace ℝ (Fin d)`, `EuclideanSpace ℝ (Fin m)`, `WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))`, Frobenius-normed `Matrix (Fin d) (Fin m) ℝ`, `Measure.infinitePi`, `TauCeti` calculus/convexity leaves, and `PaperLib` smoothness/step-size leaves) strictly inside `namespace Papers.arxiv_2405_15894`.

- **Non-theorem empirical illustrations**: Section 4 (numerical experiments) presents synthetic JAX numerical experiments illustrating Theorem 2.2 rather than formal mathematical claims. Alongside the full general proofs, `Papers/arxiv_2405_15894/StepSizeRegimes.lean` provides formal joint non-vacuity witnesses (`exists_nonvacuous_mainResult_noisy`, `exists_nonvacuous_mainResult_interpolation`, `exists_nonvacuous_parametricSgd_noisy`, `exists_nonvacuous_parametricSgd_interpolation`) instantiating every standing hypothesis and conclusion simultaneously on a concrete non-quadratic (`M > 0`), sample-dependent-Hessian (`∇²_{xx} f` depending on `ξ`) `d = 2, m = 2` objective over open `Θ = Metric.ball 0 1` and `Ω = ℕ → Bool` under `Measure.infinitePi`.
- **Formalization notes**: Three local mathematical overclaims in `arXiv:2405.15894v1` (Remark 2.3's unshifted parameter rescaling when `c > 2 / μ`; Appendix A's global integral-derivative permutation under Assumption 1 alone and missing absolute value in the gradient-norm bound on the rescaled objective `g(z; ξ)`; and Lemma C.1's claim of strict positivity of `δ_k` when `B_k = σ = 0`) are documented with compiling Lean counterexamples and proved sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2405_15894/TechnicalLemmas.lean`](Papers/arxiv_2405_15894/TechnicalLemmas.lean): Appendix C deterministic sequence lemmas (Lemmas C.1–C.4), `inexactSgdBoundDelta`, `harmonicStepSize`, and step-size rescaling arithmetic (`le_mul_sqrt_div_eight_of_two_mul_sq_le`, `exists_remark_stepsize_smoothness_counterexample`).
- [`Papers/arxiv_2405_15894/InexactSGD.lean`](Papers/arxiv_2405_15894/InexactSGD.lean): Section 3.1 & Appendix B.2 abstract inexact SGD (`IsInexactSgdObjective`, `sampleFiltration`, `IsInexactSgdNoise`, `inexactSgdIter`, `inexactSgdRmsError`, `inexactSgdRmsError_succ_sq_le`, `prop_cv_sgd_noise_euclidean`, and `exists_nonvacuous_inexactSgd_euclidean`).
- [`Papers/arxiv_2405_15894/MatrixJacobian.lean`](Papers/arxiv_2405_15894/MatrixJacobian.lean): Matrix-operator isometric identifications (`euclideanCLM`), Frobenius vs. operator norm bounds (`frobenius_norm_mul_le_euclideanCLM`, `l2_opNorm_le_frobenius`), and parameter Jacobian calculus (`jacobianMatrix` chain rule and norm equivalence).
- [`Papers/arxiv_2405_15894/Setup.lean`](Papers/arxiv_2405_15894/Setup.lean): Section 2.2 joint `(x, θ)` partial-Hessian calculus (`paramGrad`, `paramHessianXX`, `paramHessianXTheta`, `jointHessianMatrix`), Assumption 1 (`IsParametricSgdObj`), uniform operator/Frobenius bounds, positive definiteness, `1 ≤ L / μ`, and sample measurability.
- [`Papers/arxiv_2405_15894/SgdRecursion.lean`](Papers/arxiv_2405_15894/SgdRecursion.lean): Section 2 & Appendix B.1 parametric SGD (`sgdIter`), differentiability (`differentiableOn_sgdIter`), Jacobian chain-rule recursion (`sgdIterJacobian_succ`, `sgdIterJacobian_succ_perturbed`), quadratic exactness (`quadraticParamObj`), and uniform derivative boundedness (`norm_sgdIterJacobian_le`, Lemma 2.1).
- [`Papers/arxiv_2405_15894/ParametricOpt.lean`](Papers/arxiv_2405_15894/ParametricOpt.lean): Section 2.1–2.2 & Section 3.2 expected objective (`expectedObj`, `centeredExpectedObj`), local differentiation under the integral (`hasFDerivAt_expectedParamGrad_joint`, `contDiffOn_expectedParamGrad_swap`), unique implicit solution `optSol` and `C^1` Jacobian `optSolJacobian`, linear-system and quadratic-minimization characterizations (`expectedHessianXX_mul_optSolJacobian_add`, `optDerObj_optSolJacobian_add_quadratic_le`), Assumption 2 (`IsParametricSgdNoise`), and `IsInexactSgdObjective` instantiations (`isInexactSgdObjective_opt`, `isInexactSgdObjective_optDer`).
- [`Papers/arxiv_2405_15894/IntegralPermutation.lean`](Papers/arxiv_2405_15894/IntegralPermutation.lean): Appendix A standing-assumption counterexample (`appendixCounterexampleMeasure`, `appendixCounterexampleObj`, `exists_appendix_permutation_counterexample`) and repaired first- and second-order expectation-derivative permutation on convex `Θ` under joint `(x, θ)`-gradient Lipschitzness (`rescaledJointObj`, `gradient_integral_joint_eq`, `jointHessianMatrix_integral_eq`, `contDiffOn_integral_joint_of_lipschitz_joint_gradient`).
- [`Papers/arxiv_2405_15894/JacobianInexactBridge.lean`](Papers/arxiv_2405_15894/JacobianInexactBridge.lean): Section 3.2 inexact-SGD identifications for both `sgdIter` and `sgdIterJacobian`, perturbation sequence `derSgdError`, `norm_derSgdError_succ_le`, and one-step RMS bounds (`sgdIter_rmsError_succ_sq_le`, `sgdIterJacobian_rmsError_succ_sq_le`).
- [`Papers/arxiv_2405_15894/MainTheorem.lean`](Papers/arxiv_2405_15894/MainTheorem.lean): Theorem 2.2 across all three regimes: general boundedness/`limsup`/vanishing convergence, explicit polynomial & `O(log(k + 8κ^2)^2 / (k + 8κ^2))` sublinear harmonic rates, and explicit & `O(k (1 - 1/(8κ^2))^k)` interpolation rates.
- [`Papers/arxiv_2405_15894/StepSizeRegimes.lean`](Papers/arxiv_2405_15894/StepSizeRegimes.lean): Parameter monotonicity (`IsParametricSgdObj.mono_constants`, `IsParametricSgdNoise.mono_variance`), Remark 2.3 parametric counterexample (`exists_remark_stepsize_parametric_counterexample`) and repaired sublinear/interpolation rates (`remStepSize_sublinear_of_two_mul_sq_le`, `remStepSize_sublinear`, `remStepSize_interpolation_sharp`, `remStepSize_interpolation_kappaPrime`), and joint non-vacuity witnesses (`exists_nonvacuous_mainResult_noisy`, `exists_nonvacuous_mainResult_interpolation`).

## Paper-to-Lean Correspondence

| Paper Location | Paper Result | Lean Declaration(s) |
|---|---|---|
| §2.1, Eq. (Opt) | Parametric stochastic objective & unique minimizer `x⋆(θ)` | `expectedObj`, `optSol`, `existsUnique_expectedParamGrad_eq_zero`, `forall_expectedObj_le_iff` |
| §2.1, Eq. (SGD) | Parametric SGD iterates `x_k(θ)` | `sgdIter`, `sgdIter_zero`, `sgdIter_succ` |
| §2.1, Eq. (SGD') | Derivative SGD recursion `∂_θ x_{k+1}(θ)` | `sgdIterJacobian`, `differentiableOn_sgdIter`, `sgdIterJacobian_succ` |
| §2.1, linear system & Eq. (Opt') | Linear system & quadratic minimization for `∂_θ x⋆(θ)` | `expectedHessianXX_mul_optSolJacobian_add`, `optDerSampleObj`, `optDerObj`, `forall_optDerObj_le_iff` |
| §2.1, quadratic case | Quadratic exact derivative SGD identity | `quadraticParamObj`, `sgdIterJacobian_succ_quadraticParamObj` |
| §2.1, perturbed derivative recursion | Perturbed derivative SGD decomposition | `sgdIterJacobian_succ_perturbed`, `derSgdError`, `sgdIterJacobian_eq_inexactSgdIter` |
| §2.2, Assumption 1 | Standing regularity, Lipschitz Hessian/gradient, strong convexity | `IsParametricSgdObj` and structural projections in `Setup.lean` |
| §2.2, Lemma 2.1 | Uniform bound on `‖∂_θ x_k(θ)‖_F` for `η_k ≤ μ / L^2` | `norm_sgdIterJacobian_le`, `ae_norm_sgdIterJacobian_le`, `norm_sgdIterJacobian_le_prod` |
| §2.2, Assumption 2 | I.i.d. samples, optimal-point variances, basepoint integrability | `IsParametricSgdNoise` |
| §2.3, Theorem 2.2, Part 1 | General boundedness, `limsup`, and vanishing-step convergence | `mainResult_general_estimate_isBoundedUnder`, `mainResult_general_estimate`, `mainResult_general_estimate_vanishing` |
| §2.3, Theorem 2.2, Part 2 | Sublinear harmonic rate `O(log(k + 8κ^2)^2 / (k + 8κ^2))` | `mainResult_sublinear_rate_explicit`, `mainResult_sublinear_rate`, `mainResult_sublinear_rate_harmonic` |
| §2.3, Theorem 2.2, Part 3 | Interpolation rate `O(k (1 - 1/(8κ^2))^k)` when `σ = 0` | `mainResult_interpolation_rate_explicit`, `mainResult_interpolation_rate` |
| §2.3, Remark 2.3 | General `c / (k + u)` & `η ≤ μ / (4 L^2)` regimes (repaired) | `exists_remark_stepsize_parametric_counterexample`, `remStepSize_sublinear`, `remStepSize_interpolation_sharp`, `remStepSize_interpolation_kappaPrime` |
| §3.1, Assumptions 3–4 & inexact SGD recursion | Abstract inexact SGD objective, natural filtration, and recursion | `IsInexactSgdObjective`, `sampleFiltration`, `IsInexactSgdNoise`, `inexactSgdIter` |
| §3.1 & App. B.2, Proposition 3.1 | Deterministic RMS recursion for inexact SGD | `inexactSgdRmsError_succ_sq_le`, `prop_cv_sgd_noise_euclidean`, `integral_norm_inexactSgdIter_succ_sub_sq_le` |
| §3.2, derivative error bound & proof of Thm. 2.2 | State/Jacobian `IsInexactSgdObjective` bridges & perturbation bound | `isInexactSgdObjective_opt`, `isInexactSgdObjective_optDer`, `norm_derSgdError_succ_le`, `sgdIterJacobian_rmsError_succ_sq_le` |
| Appendix A (Justification of derivative–integral permutation) | Integral-derivative permutation & Assumption-1 counterexample | `exists_appendix_permutation_counterexample`, `gradient_integral_joint_eq`, `jointHessianMatrix_integral_eq`, `contDiffOn_integral_joint_of_lipschitz_joint_gradient` |
| Appendix B.1 (Proof of Lemma 2.1) | Proof of Lemma 2.1 via `(d + m) × m` block norm recursion | `augIterMatrix`, `augBlockJacobian`, `norm_sgdIterJacobian_le` |
| Appendix C, Lemma C.1 | General inexact-SGD `limsup` & boundedness sequence lemma | `inexactSgdBoundDelta`, `isBoundedUnder_of_inexactSgdRecursion`, `technical_lemma_sequence`, `limsup_le_inexactSgdBoundDelta` |
| Appendix C, Lemma C.2 | Exact-SGD harmonic sublinear sequence lemma | `harmonicStepSize`, `convergence_one_over_k_x`, `convergence_one_over_k_x_all` |
| Appendix C, Lemma C.3 | Perturbed harmonic sublinear sequence lemma | `convergence_one_over_k_der_x`, `convergence_one_over_k_der_x_all`, `convergence_one_over_k_der_x_isBigO` |
| Appendix C, Lemma C.4 | Interpolation linear-rate sequence lemma | `convergence_linear_der_x`, `convergence_linear_der_x_isBigO` |

## Verification

On the frozen commit, verify scoped compilation, linters, module-system compliance, and standard Lean axioms via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2405_15894
lake exe axioms --module Papers.arxiv_2405_15894
```

## Formalization Notes

This section records claims and intermediate steps in Franck Iutzeler, Edouard Pauwels, and Samuel Vaiter, *Derivatives of Stochastic Gradient Descent in parametric optimization* (`arXiv:2405.15894v1`, NeurIPS 2024), that do not hold literally as stated under the paper's standing hypotheses, together with compiling Lean counterexamples and sharp repairs proved in this formalization.

### 1. Unshifted parameter rescaling for `c / (k + u)` step sizes (Section 2.3, Remark 2.3)

- **Source location**: Section 2.3, Remark 2.3 (`Parts/setup.tex:174-177`).
- **Statement in source**: Remark 2.3 considers step sizes $\eta_k = c / (k + u)$ with $c \ge 2 / \mu$ and $u \ge 8 \kappa^2 = 8 (L / \mu)^2$, and asserts that replacing $\mu, \kappa, L$ directly by
  $$\mu' := \frac{2}{c} \le \mu, \qquad \kappa' := \sqrt{\frac{u}{8}} \ge \kappa, \qquad L' := \mu' \kappa' \ge L$$
  gives valid smaller strong-convexity and larger smoothness estimates for the objective, yielding the sublinear rate directly with $\mu', \kappa', L'$.
- **Why it fails**: The product $L' = \mu' \kappa' = (2 / c) \sqrt{u / 8}$ decreases as $c$ increases, so $L' \ge L$ fails whenever $c > 2 / \mu$ and $u$ satisfies $8 (L / \mu)^2 \le u < 2 c^2 L^2$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2405_15894.exists_remark_stepsize_smoothness_counterexample` (`Papers/arxiv_2405_15894/TechnicalLemmas.lean`): witnesses $\mu = 1$, $L = 1$, $c = 4 \ge 2 / \mu$, and $u = 8 \ge 8 (L / \mu)^2$, for which $\mu' = 1 / 2$, $\kappa' = 1$, and $L' = 1 / 2 < 1 = L$.
  - `Papers.arxiv_2405_15894.exists_remark_stepsize_parametric_counterexample` (`Papers/arxiv_2405_15894/StepSizeRegimes.lean`): constructs a full parametric quadratic problem on $d = m = 1$, $\Theta = B(0, 1)$, $f(x, \theta; s) = \frac{1}{2}\|x\|^2 + \langle x, \theta \rangle$, with $(M, L, \mu, c, u) = (0, 2, 1, 8, 32)$ satisfying every standing hypothesis (`IsParametricSgdObj Θ f 0 2 1`, `IsParametricSgdNoise Θ f μΩ P ξ 0`, $2 / \mu \le c$, and $8 (L / \mu)^2 \le u$), while $L' = (2 / c) \sqrt{u / 8} = 1 / 2 < 2$ violates `IsParametricSgdObj Θ f 0 L' μ'` and both state and derivative `IsInexactSgdObjective` at every $\theta \in \Theta$.
- **Sharp repair**:
  - If $u \ge 2 c^2 L^2$ holds directly, then $L' = (2 / c) \sqrt{u / 8} \ge L$ (`le_mul_sqrt_div_eight_of_two_mul_sq_le` in `TechnicalLemmas.lean`) and the unshifted substitution works cleanly (`remStepSize_sublinear_of_two_mul_sq_le`, `remStepSize_sublinear_of_two_mul_sq_le_isBigO` in `StepSizeRegimes.lean`).
  - For arbitrary $c \ge 2 / \mu$ and $u > 0$ (including $8 (L / \mu)^2 \le u < 2 c^2 L^2$), shifting the iteration index to $k_0 \in \mathbb{N}$ with $v := k_0 + u \ge 2 c^2 L^2$ makes $\eta_{k_0 + j} = c / (j + v)$ match the harmonic schedule with valid rescaled constants $\mu' = 2 / c \le \mu$ and $L' = (2 / c) \sqrt{v / 8} \ge L$, preserving the asymptotic $O(\log(k + u)^2 / (k + u))$ convergence rate (`remStepSize_sublinear` in `StepSizeRegimes.lean`).

### 2. Global integral-derivative permutation under Assumption 1 alone and missing absolute value (Section 2.2 & Appendix A)

- **Source location**: Section 2.2 (`Parts/setup.tex:133`) and Appendix A (`Parts/appendices.tex:1-41`, Eq. (24) at `Parts/appendices.tex:22-25`).
- **Statements in source**:
  1. Section 2.2 and Appendix A state that Assumptions 1 and 2 imply that $f(x, \theta; \cdot)$, $\nabla_{(x,\theta)} f(x, \theta; \cdot)$, and $\nabla^2_{(x,\theta)} f(x, \theta; \cdot)$ are integrable across $\mathbb{R}^d \times \Theta$ and allow permuting expectation and derivatives up to order 2 in $(x, \theta)$. The proof in Appendix A applies the descent lemma to the concatenated gradient $\nabla_z f(z; \xi)$ along segments joining $0$ and $z = (x, \theta)$ using an assumed $L$-Lipschitz property of $\nabla_z f$.
  2. In the Appendix A gradient-norm bound on $\|\nabla_z g(z; \xi)\|$, the upper bound writes `+ 2 g(z; ξ)` instead of `+ 2 |g(z; ξ)|`.
- **Why both fail**:
  1. Assumption 1 only assumes $\Theta \subset \mathbb{R}^m$ is open (not convex, and need not contain $0$ or line segments between points) and only assumes Lipschitz continuity of the partial $x$-gradient $\nabla_x f(\cdot, \cdot; \xi)$, placing no global growth or Lipschitz bound on $\nabla_\theta f(x, \cdot; \xi)$ (indeed, `∇^2_{\theta\theta} f` is unrestricted). Consequently, integrability at one basepoint $(x_0, \theta_0)$ and zero optimal-point variance do not imply integrability away from $\theta_0$ or of the joint Hessian anywhere.
  2. When $g(z; \xi) < 0$ (for example, $f(z; \xi) = -1$ identically on $\mathbb{R}^d \times \mathbb{R}^m$ at $z = 0$ with $L = 0$, giving $g(0; \xi) = -1$ and $\nabla_z f(0; \xi) = \nabla_z g(0; \xi) = 0$), the literal right-hand side $\|\nabla_z f(0; \xi)\| + L + 2 g(z; \xi) = -2 < 0 = \|\nabla_z g(0; \xi)\|$ is false.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2405_15894.exists_appendix_permutation_counterexample` (`Papers/arxiv_2405_15894/IntegralPermutation.lean`): constructs the geometric probability measure `appendixCounterexampleMeasure` on $\mathbb{N}$ ($\mathbb{P}(\{n\}) = 2^{-(n+1)}$) and sample objective $f(x, \theta; n) = \frac{1}{2} \|x\|^2 + 2^n \|\theta\|^2$ on $\mathbb{R}^1 \times \mathbb{R}^1$ ($\Theta = \mathbb{R}^1$), proving `IsParametricSgdObj Set.univ f 0 1 1`, integrability of $f(0, 0; \cdot)$ and $\nabla_{(x,\theta)} f(0, 0; \cdot)$, and zero optimal-point variance at $x^\star(\theta) = 0$ (`∂_\theta x^\star(\theta) = 0`), while `f x θ ·` and `∇_{(x,θ)} f x θ ·` are non-integrable for every $\theta \ne 0$ and `jointHessianMatrix f x θ ·` is non-integrable at every $(x, \theta)$ including $(0, 0)$.
- **Sharp repair**:
  - Adding `Convex ℝ Θ` and $L_{\mathrm{joint}}$-Lipschitz continuity of the full joint gradient $\nabla_{(x,\theta)} f(\cdot, \cdot; \xi)$ on $\mathbb{R}^d \times \Theta$, and replacing `2 g(z; ξ)` with `2 |g(z; ξ)|` in the Appendix A gradient-norm bound on $g(z; \xi)$, makes the rescaling dominated-convergence proof work verbatim (`abs_sub_joint_le_of_lipschitz_gradient`, `norm_gradient_rescaledJointObj_le`, `gradient_integral_joint_eq`, `jointHessianMatrix_integral_eq`, and `contDiffOn_integral_joint_of_lipschitz_joint_gradient` in `IntegralPermutation.lean`).
  - Furthermore, for Theorem 2.2 in the main text, `ParametricOpt.lean` proves the local expectation-derivative permutation needed for $\nabla_x \mathbb{E}[f]$ (`hasFDerivAt_expectedParamGrad_joint`, `contDiffOn_expectedParamGrad_swap`, `hasGradientAt_expectedObj_x`) directly on open $\Theta$ under `IsParametricSgdObj` and `IsParametricSgdNoise`, because the partial Hessians $\nabla^2_{xx} f$ and $\nabla^2_{x\theta} f$ are uniformly bounded by $L$ without requiring convexity of $\Theta$ or boundedness of $\nabla^2_{\theta\theta} f$.

### 3. Strict positivity of `\delta_k` in Lemma C.1 (Appendix C)

- **Source location**: Appendix C, Lemma C.1 (`Parts/appendices.tex:152-166`).
- **Statement in source**: Lemma C.1 assumes $B_k \ge 0$ (non-increasing) and $\sigma \ge 0$, and states that $(\delta_k)_{k \in \mathbb{N}}$, defined by
  $$\delta_k = \frac{\sqrt{B_k^2 + 2 \mu \eta_k (B_k^2 + 2 \sigma^2)} + B_k}{\mu},$$
  is *positive* ($\delta_k > 0$) and non-increasing.
- **Why it fails**: In the noiseless exact-SGD case $B_k = 0$ and $\sigma = 0$ (which satisfies every hypothesis of Lemma C.1), the formula evaluates identically to $\delta_k = 0$ (`inexactSgdBoundDelta_zero_error` in `TechnicalLemmas.lean` with $\sigma = 0$ gives `inexactSgdBoundDelta μ 0 η 0 = 0`, contradicting $\delta_k > 0$).
- **Sharp repair**: $(\delta_k)_{k \in \mathbb{N}}$ is *nonnegative* in general (`inexactSgdBoundDelta_nonneg` in `TechnicalLemmas.lean`) and strictly positive whenever $\eta_k > 0$ and either $B_k > 0$ or $\sigma \ne 0$ (`inexactSgdBoundDelta_pos`). Notice also that the proof of Lemma C.1 only divides by $\delta$ satisfying $\delta > \lim_{k \to \infty} \delta_k \ge 0$, which remains strictly positive even when $\delta_k = 0$ (`technical_lemma_sequence`, `limsup_le_inexactSgdBoundDelta` in `TechnicalLemmas.lean`).
