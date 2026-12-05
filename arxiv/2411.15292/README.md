# Influence Functions and Regularity Tangents for Efficient Active Learning (`arXiv:2411.15292v2`)

## Formalization Notes

The following discrepancies between the displayed equations in Frederik Eaton,
*"Influence functions and regularity tangents for efficient active learning"*
(`rt-preprint.tex`, `arXiv:2411.15292v2`) and the
corresponding exact mathematical identities were identified and resolved during
formalization:

1. **Factor-of-2 discrepancy in the ridge regression regularity tangent (`rt-preprint.tex`, line 927)**:
   - *Source equation*: For the unnormalized ridge objective
     $f(\theta, s) = \sum_i (X_i \theta - y_i)^2 + s \theta^\top \theta$ (line 915), line 927 writes
     $$\frac{\partial \theta^*}{\partial s} = -H^{-1} \rho = -(X^\top X + sI)^{-1}(2\theta).$$
   - *Exact identity*: Differentiating $f(\theta, s)$ twice gives
     $H = \frac{\partial^2 f}{\partial \theta^2} = 2(X^\top X + sI)$ and
     $\rho = \frac{\partial^2 f}{\partial \theta \partial s} = 2\theta$, so the factor of $2$
     cancels:
     $$-H^{-1}\rho = -\bigl(2(X^\top X + sI)\bigr)^{-1}(2\theta) = -(X^\top X + sI)^{-1}\theta.$$
   - *Formalization & witness*: Formalized with the exact factor in
     `Papers.arxiv_2411_15292.ridgeRegularityTangent_eq`; the 1-parameter witness
     `Papers.arxiv_2411_15292.ridgeRegularityTangent_factor_two_counterexample` ($n = p = 1$,
     $X = [1]$, $s = 1$, $\theta = [1]$) verifies that $-H^{-1}\rho = -[1/2]$ whereas
     $-(X^\top X + sI)^{-1}(2\theta) = -[1]$.

2. **Matrix-inverse omission in the LOOCV self-influence formula (`rt-preprint.tex`, lines 608, 614, and 955)**:
   - *Source equation*: Lines 608 and 614 write $\sigma_j H \sigma_j$ in the leave-one-out
     perturbation objective $G_{\mathrm{pert}}(s)$ (and line 955 writes $-\sigma_{z'}^\top H \sigma_z$),
     whereas lines 583 and 616 state the intended inverse-Hessian form $\sigma_j^\top H^{-1} \sigma_j$.
   - *Exact identity*: Using $\mathcal{I}_{\mathrm{up,params}}(z_j) = -H^{-1}\sigma_j$, the
     first-order leave-one-out loss perturbation is
     $L(z_j, \theta^*) - \mathcal{I}_{\mathrm{up,params}}(z_j)^\top \sigma_j = L(z_j, \theta^*) + \sigma_j^\top H^{-1} \sigma_j$.
   - *Formalization & witness*: Formalized with $H^{-1}$ in
     `Papers.arxiv_2411_15292.loocvPerturbationApprox` and
     `Papers.arxiv_2411_15292.loocv_firstOrder_term_eq`, with the 1D witness
     `Papers.arxiv_2411_15292.loocv_selfInfluence_hessian_vs_inv_counterexample` ($H = 2$, $\sigma = 1$,
     comparing $\sigma^\top H \sigma = 2$ against $\sigma^\top H^{-1} \sigma = 1/2$).

3. **Additive constant in $\log Z$ in the Gaussian likelihood derivation (`rt-preprint.tex`, lines 291–300)**:
   - *Source equation*: For $Z = \sqrt{\pi / \alpha}$ per observation ($n$ observations), line 291
     states that $\log Z(\alpha)$ is added to the negative log-likelihood objective, and line 296
     writes $\log Z = -\frac{n}{2}\log(\alpha/\pi) = -\frac{n}{2}\log\alpha + C$, where
     $C = \frac{n}{2}\log\pi$ is omitted when minimizing over $\alpha$ in line 300
     ($f(z, \theta, \alpha) = \alpha \sum_{i=1}^n (\theta^\top x_i - y_i)^2 - \frac{n}{2}\log\alpha$).
   - *Exact identity*: $\log Z = -\frac{n}{2}\log\alpha + \frac{n}{2}\log\pi$, and minimizing
     $f_{\mathrm{MLE}}(\alpha) = \alpha S - \frac{n}{2}\log\alpha$ gives
     $\frac{1}{2\alpha} = \frac{S}{n}$ (line 304).
   - *Formalization*: Formalized in `Papers.arxiv_2411_15292.log_gaussianNormConst`,
     `Papers.arxiv_2411_15292.mlePrecision_critical_iff`, and
     `Papers.arxiv_2411_15292.mlePrecision_le`.

4. **Exponent sign in the Gaussian density formula (`rt-preprint.tex`, line 674)**:
   - *Source equation*: Line 674 writes $p_y(y \mid x, \theta) = \sqrt{\frac{\alpha}{\pi}} \exp(\alpha (y - \theta^\top x)^2)$
     with a missing minus sign inside the exponential, whereas line 673 specifies the normal
     distribution $N(\theta^\top x, \frac{1}{2\alpha})$.
   - *Exact identity*: For precision $2\alpha > 0$ (variance $v = \frac{1}{2\alpha}$), the Gaussian
     density has exponent $-\alpha(y - \theta^\top x)^2 = -\frac{(y - \theta^\top x)^2}{2v}$, which
     integrates to $1$ and yields the exact mean and variance formulas proved in
     `Papers.arxiv_2411_15292.olsLinearQueryHeuristic_eq_zero` and
     `Papers.arxiv_2411_15292.olsSquaredTotalInfluence_expectation`.

5. **Argument evaluation in the complexity reparametrization formula (`rt-preprint.tex`, line 453)**:
   - *Source equation*: For $\tilde{R}(\theta) = t(R(\theta))$, line 453 writes
     $\tilde{\theta}^*(s) = \theta^*(s t')$ without indicating the evaluation point of $t'$.
   - *Exact identity*: By the chain rule (line 447), $\nabla_\theta (s \tilde{R}(\theta)) = s\, t'(R(\theta)) \nabla_\theta R(\theta)$,
     so $\theta^*$ is stationary for $(\tilde{R}, s)$ if and only if it is stationary for
     $(R, s \cdot t'(R(\theta^*)))$ (matching line 456).
   - *Formalization*: Formalized in `Papers.arxiv_2411_15292.gradient_reparametrizedRegularizer`
     and `Papers.arxiv_2411_15292.reparametrized_stationarity_eq`.

6. **Step-size power in parameter-scaled LiSSA (`rt-preprint.tex`, lines 1567–1568)**:
   - *Source equation*: Under the parameter rescaling $\theta' = \sqrt{\eta}\,\theta$ ($\eta > 0$),
     $H' = \eta^{-1} H$ and $v' = \eta^{-1} v$ (lines 1562–1564). In lines 1567–1568, the
     coefficient $\eta$ is written outside $(v' - \ell'_t h'_t)$, which cancels $\eta^{-1}$ in
     $\eta v' = v$ and $\eta \ell'_t = \ell_t$ rather than giving the $\eta$-step recursion
     $h'_{t+1} = h'_t + \eta(v' - \ell'_t h'_t)$ unless $v'$ is scaled by $\eta^{-1}$ while
     the step size $\eta$ is applied to $v'$ (or $h'_{t+1} = (I - \eta \ell'_t) h'_t + \eta v'$
     where $v' = \eta^{-1} v$ recovers unscaled LiSSA, and $h'_{t+1} = (I - \eta \ell'_t) h'_t + \eta v$
     recovers step-size-$\eta$ LiSSA).
   - *Formalization*: Both scaling identities are explicitly formalized in
     `Papers.arxiv_2411_15292.scaledLissa_eq_paramScaledLissa` and
     `Papers.arxiv_2411_15292.scaledLissa_sq_paramScaled_eq`.

## Source & Attribution

- **Title**: *Influence functions and regularity tangents for efficient active learning*
- **Author(s)**: Frederik Eaton
- **Copyright**: Copyright © 2025 Frederik Eaton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.15292 (`arXiv:2411.15292v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, variational/implicit-function
derivations, Gaussian expectation formulas, dual-number forward-mode automatic differentiation
identities, and algorithmic equivalences in `rt-preprint.tex`
(`arXiv:2411.15292v2`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Regression, Bayesian Precision MLE & Ridge Regularity Tangents**
  (`Papers.arxiv_2411_15292.RegressionRegularization`):
  - Empirical risk, ordinary and nonlinear least squares, and $L_2$/general regularized
    objectives on `EuclideanSpace ℝ (Fin p)`.
  - Gaussian negative log-likelihood precision estimation (`gaussianNegLogLik`), proving that
    the inverse variance $\frac{1}{2\alpha}$ equals the empirical mean squared residual
    $\frac{S}{n}$ at the unique critical point (`mlePrecision_critical_iff`) and global
    minimizer (`mlePrecision_le`), as well as scale invariance of MAP parameter minimizers and
    stationarity equivalence under smooth complexity reparametrization $\tilde{R} = t \circ R$
    (`reparametrized_stationarity_eq`).
  - Ridge regression normal equations $\theta^*(s) = (X^\top X + sI)^{-1} X^\top y$
    (`ridge_stationarity_iff_normal_eq`), positive definiteness of $X^\top X + sI$ for $s > 0$
    (`ridgeMatrix_posDef`), polynomial Vandermonde design matrices (`polyDesignMatrix`), and
    the exact ridge regularity tangent $-(X^\top X + sI)^{-1}\theta^*$
    (`ridgeRegularityTangent_eq`).

- **Influence Functions, Regularity Tangent Duality & Multi-User Regularization**
  (`Papers.arxiv_2411_15292.InfluenceAndRegularityTangent`):
  - Implicit-function extremum sensitivity $\frac{d\theta^*}{dt}(t_0) = -H^{-1}\frac{\partial^2 f}{\partial t\,\partial\theta}$
    (`hasStrictFDerivAt_implicitOptimizer`) via `HasStrictFDerivAt.implicitFunctionOfProdDomain`.
  - Koh–Liang upweighting influence functions $\mathcal{I}_{\mathrm{up,params}}(z)$ and
    $\mathcal{I}_{\mathrm{up,loss}}(z, z_{\mathrm{test}})$, reciprocity under self-adjoint $H$
    (`upweightLossInfluence_symm`), and the leave-one-out cross-validation perturbation
    approximation $G_{\mathrm{pert}}(s)$ (`loocvPerturbationApprox`).
  - Active learning expectations under `ProbabilityTheory.gaussianReal`: vanishing of the
    linear query heuristic (`olsLinearQueryHeuristic_eq_zero`) and the closed-form expectation
    $4\sigma^2 \langle \sigma_T, H^{-1} x \rangle^2$ for squared total influence
    (`olsSquaredTotalInfluence_expectation`).
  - Core regularity-tangent duality $\frac{dL(z, \theta^*)}{ds} = \mathcal{I}_{\mathrm{up,reg}}(z)$
    (`regularityTangent_duality`), general two-parameter extremum duality
    (`twoParam_extremum_duality`, `bilinear_extremum_duality`), restricted-$L_2$ specialization,
    equivalence between total dataset influence and the negative regularity tangent
    (`totalInfluence_eq_neg_regularityTangent`), and multi-user block-separable influence
    identities (`sharedTemplate_regularityTangent_chain`, `multiUser_regularityTangent_duality`).

- **Forward-Mode Automatic Differentiation (SGDF) & LiSSA Equivalence**
  (`Papers.arxiv_2411_15292.SGDFAndLiSSA`):
  - Dual-number arithmetic (`DualNumber ℝ`) and forward-mode chain rule (`dualForwardEval_comp`).
  - Dual-number gradient descent (`dualGradientDescentStep`), primal/tangent update laws
    (`dualGradientDescentStep_fst`, `dualGradientDescentStep_snd`), fixed-point characterization
    (`dualGradientDescentStep_fixedPoint_iff`), and Hessian-vector product identities
    (`hessianVec_eq_directional_deriv_grad`, `grad_inner_grad_eq_adjoint_hessianVec`).
  - Stochastic gradient descent with forward-mode differentiation (`sgdfDataStep`,
    `sgdfRegStep`, `sgdfCombinedStep`) and $L_2$ parameter-plus-tangent shrinkage
    (`sgdfRegStep_l2`).
  - LiSSA Horner polynomial / Neumann series expansion (`lissaHornerStep_iterate`), objective-
    and parameter-scaled LiSSA updates (`scaledLissa_eq_paramScaledLissa`), equivalence between
    combined SGDF and step-size-scaled LiSSA at stationary points
    (`sgdfCombinedStep_eq_neg_scaledLissa`), and reduction of arbitrary inverse-Hessian-vector
    products $H^{-1}v$ to regularity tangents (`hvp_as_regularityTangent`).

Empirical R plots (`Section 3.3`, Figures 1–4) and informal hardware/future-work remarks are
outside the scope of mathematical formalization. See `## Formalization Notes` for resolved typographical
discrepancies in the source preprint.
