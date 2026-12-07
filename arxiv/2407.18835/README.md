# Robust Estimation of Polychoric Correlation (`arXiv:2407.18835v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, derivatives, consistency,
sandwich asymptotic normality, Fisher efficiency, and plug-in Wald inference theory of *Robust
Estimation of Polychoric Correlation* by Max Welz, Patrick Mair, and Andreas Alfons
(`arXiv:2407.18835v5`).

## Formalization Notes

- **Title**: *Robust Estimation of Polychoric Correlation*
- **Authors**: Max Welz, Patrick Mair, Andreas Alfons
- **Source Version**: `arXiv:2407.18835v5` (`robpolycor.tex`)

All results in this formalization hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). One typographical corner-index discrepancy in a displayed second-order derivative formula in Appendix A.2.2 is recorded below together with its Lean counterexample and amended statement.

---

### 1. Cross-Threshold Second Partial Derivative in Appendix A.2.2 (`robpolycor.tex`, lines 1288–1299)

- **Source location**: `arXiv:2407.18835v5`, `robpolycor.tex`, Appendix A.2.2 (*Second order terms*), lines 1288–1299.
- **Note**: For an ordinal cell $(x, y) \in \mathcal{X} \times \mathcal{Y}$, a row threshold index $k \in \{1, \dots, K_X - 1\}$, and a column threshold index $l \in \{1, \dots, K_Y - 1\}$, the displayed formula on lines 1289–1298 writes
  $$
  \frac{\partial^2 p_{xy}(\boldsymbol{\theta})}{\partial a_k \partial b_l}
  =
  \begin{cases}
    \dfrac{\partial^2}{\partial a_k \partial b_l}\Phi_2(a_x, b_y; \rho) & \text{if } (k, l) \in \{(x, y), (x - 1, y - 1)\}, \\[1.2ex]
    -\dfrac{\partial^2}{\partial a_k \partial b_l}\Phi_2(a_x, b_y; \rho) & \text{if } (k, l) \in \{(x - 1, y), (x, y - 1)\}, \\[1.2ex]
    0 & \text{otherwise}.
  \end{cases}
  $$
  Both nonzero branches evaluate at the upper-right cell corner $(a_x, b_y)$ rather than at the active threshold corner $(a_k, b_l)$ coming from the four-corner inclusion–exclusion expansion `(eq:pxyhessianapp)` (`robpolycor.tex`, lines 1231–1240):
  1. Under the literal differential operator reading $\frac{\partial^2}{\partial a_k \partial b_l}\Phi_2(a_x, b_y; \rho)$, whenever $(k, l) \in \{(x - 1, y - 1), (x - 1, y), (x, y - 1)\}$ at least one differentiation variable is distinct from $(a_x, b_y)$, so $\frac{\partial^2}{\partial a_k \partial b_l}\Phi_2(a_x, b_y; \rho) = 0$.
  2. Under the cross-density reading $\pm \phi_2(a_x, b_y; \rho)$ (via $\frac{\partial^2}{\partial u \partial v}\Phi_2(u, v; \rho) = \phi_2(u, v; \rho)$ on lines 1267–1270), the density is evaluated at $(a_x, b_y)$ rather than $(a_k, b_l)$ (and is undefined at boundary cells with $x = K_X$ or $y = K_Y$ where $a_{K_X} = +\infty$ or $b_{K_Y} = +\infty$, even when $(k, l) = (K_X - 1, K_Y - 1)$ is a finite interior threshold corner).
- **Lean counterexample**: `Papers.arxiv_2407_18835.errata_crossThresh_hessian_counterexample` in `Papers/arxiv-2407.18835/FisherInfo.lean` instantiates the admissible $3 \times 3$ polychoric parameter $\boldsymbol{\theta} = (0, (0, 1), (0, 1))^\top \in \boldsymbol{\Theta}$ (`mkPolychoricParam 0 ![0, 1] ![0, 1] ∈ polychoricParamSet 3 3`) at the interior cell corresponding to $(x, y) = (2, 2)$ (`cell = (1, 1)` in 0-indexed `Fin 3 × Fin 3`) and $(k, l) = (1, 1) = (x - 1, y - 1)$ (`a₁ = 0`, `a₂ = 1`, `b₁ = 0`, `b₂ = 1`). It proves that the actual second cross-partial derivative $\frac{\partial^2 p_{2,2}(\boldsymbol{\theta})}{\partial a_1 \partial b_1}$ equals $\phi_2(0, 0; 0) = (2\pi)^{-1} > 0$, whereas $\frac{\partial^2}{\partial a_1 \partial b_1}\Phi_2(a_2, b_2; 0) = 0 \ne (2\pi)^{-1}$ and $\phi_2(a_2, b_2; 0) = \phi_2(1, 1; 0) = (2\pi)^{-1} e^{-1} \ne (2\pi)^{-1}$.
- **Formalized statement**: Evaluating each active corner at $(a_k, b_l)$ in accordance with `(eq:pxyhessianapp)` (`robpolycor.tex`, lines 1231–1240) gives
  $$
  \frac{\partial^2 p_{xy}(\boldsymbol{\theta})}{\partial a_k \partial b_l}
  =
  \begin{cases}
    \phi_2(a_k, b_l; \rho) & \text{if } (k, l) \in \{(x, y), (x - 1, y - 1)\}, \\[1.0ex]
    -\phi_2(a_k, b_l; \rho) & \text{if } (k, l) \in \{(x - 1, y), (x, y - 1)\}, \\[1.0ex]
    0 & \text{otherwise},
  \end{cases}
  $$
  which is formalized in `Papers.arxiv_2407_18835.polychoricProbHessian` (`polychoricProbHessian_rowThresh_colThresh` and `polychoricProbHessian_colThresh_rowThresh`) and verified as the exact Fréchet and coordinate second derivative of `polychoricProb` in `Papers.arxiv_2407_18835.hasFDerivAt_polychoricProbGrad` and `Papers.arxiv_2407_18835.hasDerivAt_polychoricProbGrad_coord` in `Papers/arxiv-2407.18835/FisherInfo.lean`.

## Source & Attribution

- **Title**: *Robust Estimation of Polychoric Correlation*
- **Author(s)**: Max Welz, Patrick Mair, Andreas Alfons
- **Copyright**: Copyright © 2025 Max Welz, Patrick Mair, Andreas Alfons (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.18835 (`arXiv:2407.18835v5`); DOI: https://doi.org/10.1017/psy.2025.10066; *Psychometrika* 91 (2026), 247–278
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All formalized definitions, lemmas, propositions, and theorems hold under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or unproved
conjecture hypotheses.

- **Formalized mathematical content** (Sections 3–5, Section 6.1 confidence interval definitions,
  Section 8.1 latent correlation definition, and Appendix A):
  - Standard bivariate Gaussian distribution, joint Lebesgue density, extended-threshold cumulative
    distribution function on `[-\infty, +\infty]^2`, rectangle positivity, and Plackett–Tallis
    first- and second-order partial derivatives (`PaperLib/Probability/Distributions/BivariateGaussian.lean`).
  - Pearson residuals, the one-sided robust discrepancy function $\varphi_c$ over $c \in [0, \infty]$
    (`c : ℝ≥0∞`), convexity, $C^1$ regularity, failure of second-order differentiability at finite
    cutoff $z = c$, Kullback–Leibler and multinomial log-likelihood equivalence at $c = \infty$,
    nonnegativity, and simplex zero-loss characterization (`Discrepancy.lean`).
  - Bivariate polychoric discretization and cell probabilities $p_{xy}(\boldsymbol{\theta})$ over
    $\boldsymbol{\Theta} \subset \mathbb{R}^{K_X + K_Y - 1}$, global parameter identifiability for
    $K_X, K_Y \ge 2$, exact saturation of the $2 \times 2$ tetrachoric model, two-step univariate
    normal quantile threshold estimators, Huber partial misspecification $G_\varepsilon =
    (1 - \varepsilon)\Phi_2(\cdot; \rho_*) + \varepsilon H$ for $\varepsilon \in [0, 1/2)$,
    equivalence of contamination-specific discretization thresholds with true thresholds,
    consequential vs. non-consequential contamination, and population Fisher consistency of the
    minimum-discrepancy loss for every $c \in [0, \infty]$ (`Model.lean`).
  - Closed-form first-order gradient (`Derivatives.lean`) and symmetric second-order Hessian
    (`FisherInfo.lean`) of $p_{xy}(\boldsymbol{\theta})$ across all correlation and row/column
    threshold blocks (Appendix A.2), likelihood score $\boldsymbol{s}_{xy}(\boldsymbol{\theta})$,
    and positive definiteness and invertibility of the polychoric Fisher information matrix on
    $\boldsymbol{\Theta}$ for $K_X, K_Y \ge 2$.
  - Multinomial covariance $\boldsymbol{\Omega} = \mathrm{diag}(\boldsymbol{f}_\varepsilon) -
    \boldsymbol{f}_\varepsilon \boldsymbol{f}_\varepsilon^\top$, empirical relative frequency
    central limit theorem, consistency of two-step quantile threshold estimators, measurable
    finite-sample minimum-discrepancy estimator $\hat{\boldsymbol{\theta}}_N$, and consistency in
    probability $\hat{\boldsymbol{\theta}}_N \xrightarrow{\mathbb{P}} \boldsymbol{\theta}_0$
    (`Consistency.lean`).
  - Closed-form loss gradient, loss Hessian $\boldsymbol{M}(\boldsymbol{\theta})$, weighted score
    matrix $\boldsymbol{W}(\boldsymbol{\theta})$, score covariance
    $\boldsymbol{U}(\boldsymbol{\theta}) = \boldsymbol{W}(\boldsymbol{\theta})\boldsymbol{\Omega}
    \boldsymbol{W}(\boldsymbol{\theta})^\top$, sandwich covariance
    $\boldsymbol{\Sigma}(\boldsymbol{\theta}) = \boldsymbol{M}(\boldsymbol{\theta})^{-1}
    \boldsymbol{U}(\boldsymbol{\theta}) \boldsymbol{M}(\boldsymbol{\theta})^{-1}$, positive
    definiteness, White–Huber reduction at $c = \infty$, inverse-Fisher collapse at
    $\varepsilon = 0$, $c = 0$ knot violation at $\varepsilon = 0$, and joint continuity around
    knot-avoiding $(\boldsymbol{\theta}_0, \boldsymbol{f})$ (`SandwichMatrix.lean`).
  - Main asymptotic theorem (`Theorem 1` in Appendix A.1, `Asymptotics.lean`): Bahadur linear
    representation, joint consistency in probability and multivariate Gaussian sandwich limit
    $\sqrt{N}(\hat{\boldsymbol{\theta}}_N - \boldsymbol{\theta}_0) \xrightarrow{\mathrm{d}}
    \mathcal{N}_d(\boldsymbol{0}, \boldsymbol{\Sigma}(\boldsymbol{\theta}_0))$ under general i.i.d.
    sampling and directly under Huber-contaminated latent polychoric sampling with
    $\varepsilon \in [0, 1/2)$, unconditional first- and second-order Fisher efficiency under
    correct specification for every $c > 0$, and concrete $3 \times 3$ non-vacuity and
    active-downweighting witnesses at the default tuning constant $c = 0.6$.
  - Consistent plug-in sandwich covariance estimation
    $\hat{\boldsymbol{\Sigma}}_N(\hat{\boldsymbol{\theta}}_N) \xrightarrow{\mathbb{P}}
    \boldsymbol{\Sigma}(\boldsymbol{\theta}_0)$, coordinate standard errors, studentized pivot
    asymptotic normality, and end-to-end asymptotic $(1 - \alpha)$ coverage and interval length of
    two-sided Wald confidence intervals (`Inference.lean`).

- **Empirical and computational material outside theorem scope**: R/`C++` software implementation
  notes (`robcat`, L-BFGS-B / Nelder–Mead heuristics in Section 5.3 and Appendix B), Monte Carlo
  simulation studies under partial and Clayton-copula distributional misspecification (Sections 6,
  8.2, and Appendices C–E), and the empirical Big Five personality dataset analysis (Section 7 and
  Appendix F).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv-2407.18835.lean` | Umbrella module re-exporting all formalization modules |
| `Papers/arxiv-2407.18835/Discrepancy.lean` | Pearson residuals, robust discrepancy function $\varphi_c$, convexity, knot non-smoothness, and contingency-table discrepancy loss |
| `Papers/arxiv-2407.18835/Model.lean` | Polychoric parameter space, latent discretization, cell probabilities, identifiability, tetrachoric saturation, two-step thresholds, Huber contamination, and Fisher consistency |
| `Papers/arxiv-2407.18835/Derivatives.lean` | Extended-threshold (`EReal`) corner calculus and closed-form polychoric cell-probability gradient (Appendix A.2.1) |
| `Papers/arxiv-2407.18835/FisherInfo.lean` | Closed-form symmetric cell-probability Hessian (Appendix A.2.2), likelihood score, and positive-definite Fisher information |
| `Papers/arxiv-2407.18835/Consistency.lean` | Multinomial covariance, empirical frequency CLT, measurable finite-sample robust estimator, and consistency in probability |
| `Papers/arxiv-2407.18835/SandwichMatrix.lean` | Loss gradient, Hessian $\boldsymbol{M}(\boldsymbol{\theta})$, score covariance $\boldsymbol{U}(\boldsymbol{\theta})$, sandwich covariance $\boldsymbol{\Sigma}(\boldsymbol{\theta})$, and local regularity |
| `Papers/arxiv-2407.18835/Asymptotics.lean` | Bahadur representation, sandwich asymptotic normality (Theorem 1 in Appendix A.1), zero-contamination Fisher efficiency, and $3 \times 3$ non-vacuity witnesses |
| `Papers/arxiv-2407.18835/Inference.lean` | Plug-in sandwich covariance consistency, standard errors, studentized pivots, and end-to-end asymptotic Wald confidence interval coverage |
| `## Formalization Notes` | Documentation and Lean counterexample for the Appendix A.2.2 cross-threshold second-derivative display discrepancy |

## Source Formalization Notes

One typographical corner-evaluation discrepancy in the displayed cross-threshold second partial
derivative formula in Appendix A.2.2 (`robpolycor.tex`, lines 1288–1299) is documented with a
concrete $3 \times 3$ counterexample and amended statement in `## Formalization Notes`.
