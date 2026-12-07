# Optimization of Discrete Parameters Using the Adaptive Gradient Method and Directed Evolution

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, relaxation operators, adaptive gradient
dynamics, evolutionary hyperparameter selection, and 0–1 Knapsack Problem analysis from
`arXiv:2401.06834v1`.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing
Andrei Beinarovich, Sergey Stepanov, and Alexander Zaslavsky,
*"Optimization of Discrete Parameters Using the Adaptive Gradient Method and Directed Evolution"*,
`arXiv:2401.06834v1` (2024-01-12), https://arxiv.org/abs/2401.06834.

---

### 1. Scale Normalization Factor in the Logistic Density (Section 3.2, Equation (4))

- **Compiled source location (`arXiv:2401.06834v1`)**: Section 3.2 (*The Stochastic Sigmoid*),
  Equation (4) (`main.tex`, line 285):
  $$f(t) = \frac{e^{-t/s}}{(1 + e^{-t/s})^2}, \qquad F(t) = \int_{-\infty}^t f(z)\,dz = \sigma(t/s).$$
- **Note**: For dispersion parameter $s > 0$, the antiderivative of
  $z \mapsto e^{-z/s} / (1 + e^{-z/s})^2$ is $s\,\sigma(z / s)$, so the cumulative integral of the
  displayed kernel over $(-\infty, t]$ equals $s\,\sigma(t / s)$ rather than $\sigma(t / s)$. Thus
  both equalities in Equation (4) agree simultaneously only at $s = 1$; for general $s > 0$, the
  normalized probability density of $\mathcal{L}(0, s)$ carries a factor of $1 / s$, namely
  $f(t) = \frac{e^{-t/s}}{s\,(1 + e^{-t/s})^2}$.
- **Formalized counterexample and amended statement**
  (`Papers/arxiv_2401_06834/HotStochasticSigmoid.lean`):
  - `Papers.arxiv_2401_06834.erratum_eq4_unnormalized_logistic_integral` proves
    $\int_{-\infty}^t \frac{e^{-z/s}}{(1 + e^{-z/s})^2}\,dz = s\,\sigma(t / s)$ for every $s > 0$
    and $t \in \mathbb{R}$.
  - `Papers.arxiv_2401_06834.erratum_eq4_unnormalized_logistic_integral_ne` proves that for every $s > 0$ with
    $s \neq 1$ and every $t \in \mathbb{R}$, this integral is unequal to $\sigma(t / s)$.
  - `Papers.arxiv_2401_06834.erratum_eq4_counterexample` exhibits the concrete witness $s = 2 > 0$, $t = 0$,
    where the unnormalized integral evaluates to $1$ while $\sigma(0 / 2) = 1 / 2$.
  - `Papers.arxiv_2401_06834.integral_logisticPDFReal_zero_Iic` proves the normalized identity
    $\int_{-\infty}^t f_{\mathcal{L}(0, s)}(z)\,dz = \sigma(t / s)$ for all $s > 0$ and
    $t \in \mathbb{R}$ using `TauCeti.Probability.logisticPDFReal 0 s`. All downstream stochastic
    sigmoid distribution statements in Equation (5) and Appendix A hold without modification.

---

### 2. Step-Size Divisor $1 / \lambda$ in the Displayed CONGA Penalty Weight (Section 3.3, Equation (6) and Appendix B, Equation (10))

- **Compiled source location (`arXiv:2401.06834v1`)**: Section 3.3 (*CONGA - CONstrained Gradient
  descent with Adaptation*), Equation (6) (`main.tex`, line 337), and
  Appendix B, Equations (8)–(10) (specifically Equations (9)–(10), `main.tex`, lines 644–651):
  $$w(\mathbf{x} - \lambda \nabla L) = (1 - \mu)\,w(\mathbf{x}), \qquad
    \gamma = \frac{\nabla v \nabla w + \mu w}{w^{\nu - 1} (\nabla w)^2}, \qquad
    \gamma = \max(0, \gamma).$$
- **Note**: Substituting $\nabla L = -\nabla v + \gamma w^{\nu - 1} \nabla w$ into
  the first-order Taylor expansion $w(\mathbf{x}) - \lambda \nabla L \cdot \nabla w(\mathbf{x}) =
  (1 - \mu)\,w(\mathbf{x})$ divides the $\mu w$ term by the learning rate $\lambda$:
  $$\gamma = \frac{\nabla v \cdot \nabla w + \mu w / \lambda}{w^{\nu - 1} \|\nabla w\|^2}.$$
  Algorithm 1 (`main.tex`, line 385) and the $\mu = 1$ expression $r_3$ in
  Appendix B (Equation (11), `main.tex`, line 672) include this $1 / \lambda$ factor, whereas
  Equations (6) and (10) omit $1 / \lambda$. Without dividing $\mu w$ by $\lambda$, the first-order
  linearized step produces $(1 - \lambda \mu)\,w(\mathbf{x})$ rather than $(1 - \mu)\,w(\mathbf{x})$
  whenever $w(\mathbf{x}) > 0$, $\nabla w(\mathbf{x}) \neq 0$, $\lambda \neq 1$, $\mu \neq 0$, and
  $\nabla v \cdot \nabla w + \mu w \ge 0$.
- **Formalized counterexample and amended statement**
  (`Papers/arxiv_2401_06834/AdaptiveGradient.lean`):
  - `Papers.arxiv_2401_06834.erratum_eq6_eq9_linearized_eq` proves that the unscaled formula yields
    $w - \lambda \langle \nabla L, \nabla w \rangle = (1 - \lambda \mu)\,w$, which differs from
    $(1 - \mu)\,w$ whenever $\lambda \neq 1$ and $\mu \neq 0$.
  - `Papers.arxiv_2401_06834.erratum_eq6_eq9_counterexample` evaluates the paper's two-dimensional continuous
    circular benchmark (Appendix B, $v(x, y) = x^2 + y^2 > 0$,
    $w(x, y) = (x - 1)^2 + (y - 1)^2 - 1$) at the infeasible point $p = (3, 1)$ with
    $\lambda = 1 / 10$, $\mu = 1 / 2 \in [0, 1]$, and $\nu = 2 > 1$ (where $v(p) = 10 > 0$,
    $w(p) = 3 > 0$, and $\nabla w(p) \neq 0$): the unscaled formula gives linearized violation
    $57 / 20 \neq 3 / 2 = (1 - \mu)\,w(p)$, whereas the Algorithm 1 formula `Papers.arxiv_2401_06834.congaGamma`
    gives $3 / 2$ exactly.
  - `Papers.arxiv_2401_06834.congaGammaRaw` and `Papers.arxiv_2401_06834.congaGamma` adopt the Algorithm 1 formula
    $(\langle g_v, g_w \rangle + \mu w / \mathrm{lr}) / (w^{\nu - 1} \|g_w\|^2)$ and satisfy the
    exact and unconditional first-order contraction theorems
    `Papers.arxiv_2401_06834.conga_linearized_eq_of_nonneg` and `Papers.arxiv_2401_06834.conga_linearized_le`.

---

### 3. Inequality Direction in Prose Descriptions of the Allowed and Forbidden Regions (Section 3 and Section 3.3)

- **Compiled source location (`arXiv:2401.06834v1`)**: Section 3 (`main.tex`,
  line 228) and Section 3.3 (`main.tex`, line 323).
- **Note**: Equation (1) (`main.tex`, line 215) formulates the constraint as
  $w(\mathbf{x}) \le 0$, Equation (2) (`main.tex`, line 220) defines the loss
  $L(\mathbf{x}) = -v(\mathbf{x}) + \frac{\gamma}{\nu}[\max(0, w(\mathbf{x}))]^\nu$ penalizing
  violations of $w(\mathbf{x}) \le 0$ (`main.tex`, line 223), and Section 3.3 (`main.tex`, line 326)
  and Appendix B (`main.tex`, line 637) identify the forbidden region as $w(\mathbf{x}) > 0$. Two
  prose remarks invert the inequality direction: line 228 refers to *"the transition point from the
  allowed region $w(\mathbf{x}) \ge 0$ to the forbidden one $w(\mathbf{x}) < 0$"*, and line 323
  states *"the penalty is zero when $w(\mathbf{x}) \ge 0$, and different from zero otherwise"*.
  For $\gamma > 0$ and $\nu > 0$, the penalty term $\frac{\gamma}{\nu}[\max(0, w(\mathbf{x}))]^\nu$
  in Equation (2) vanishes if and only if $w(\mathbf{x}) \le 0$.
- **Formalized counterexample and amended statement** (`Papers/arxiv_2401_06834/PenaltyLoss.lean`):
  - `Papers.arxiv_2401_06834.penalty_term_eq_zero_iff` proves that for $\gamma > 0$ and $\nu > 0$,
    $(\gamma / \nu)\,(\max(0, w(x)))^\nu = 0 \iff w(x) \le 0$.
  - `Papers.arxiv_2401_06834.knapsackFin2_erratum_penalty_sign` exhibits a two-item binary knapsack instance on
    `binarySet (Fin 2)` with positive objective values ($v(x_{11}) = 7 > 0$, $v(x_{01}) = 4 > 0$,
    $\gamma = 1$, $\nu = 2$) where the overpacked binary vector $x_{11} = (1, 1)$ satisfies
    $w(x_{11}) = 1 > 0$ and incurs nonzero penalty $1 / 2 \neq 0$, while the feasible binary vector
    $x_{01} = (0, 1)$ satisfies $w(x_{01}) = -1 < 0$ and incurs zero penalty.
  - `Papers.arxiv_2401_06834.IsAllowed`, `Papers.arxiv_2401_06834.allowedRegion`, and `Papers.arxiv_2401_06834.forbiddenRegion` follow
    Equations (1) and (2) (`w x ≤ 0` and `0 < w x`).

## Source & Attribution

- **Title**: *Optimization of Discrete Parameters Using the Adaptive Gradient Method and Directed
  Evolution*
- **Authors**: Andrei Beinarovich, Sergey Stepanov, Alexander Zaslavsky
- **Copyright**: Copyright © 2024 Andrei Beinarovich, Sergey Stepanov, Alexander Zaslavsky
  (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2401.06834 (`arXiv:2401.06834v1`, published 2024-01-12;
  `arXiv math.OC`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is"
  and "as-available", without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2401_06834/`,
  the umbrella module `Papers/arxiv_2401_06834.lean`, and the accompanying `README.md`
  (including `## Formalization Notes`) constitute an AI-generated formal mathematical adaptation of the source
  preprint `arXiv:2401.06834v1`, translating its definitions, algorithms, derivations, and concrete
  benchmark instances into machine-checked Lean 4 theorems. No endorsement by, or affiliation with,
  the original authors or copyright holders is implied.

## Mathematical Scope

All formalized theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorem axioms and zero unproven conjecture hypotheses.

- **Formalized in full**:
  - Constrained binary optimization over $\{0, 1\}^n \subset \mathbb{R}^n$, the positive-part power
    penalty loss $L(\mathbf{x}) = -v(\mathbf{x}) + \frac{\gamma}{\nu}[\max(0, w(\mathbf{x}))]^\nu$,
    exact penalty threshold equivalence on finite sets and binary hypercubes, small-$\gamma$ escape
    into the forbidden region, $C^1$ boundary smoothness for $\nu > 1$, and the $\nu = 1$ boundary
    cusp (Section 3, Section 3.3, Appendix B).
  - The Heaviside step function, vanishing discrete composite gradients, the temperature-scaled hot
    sigmoid $\sigma(t / \tau)$ and its $\tau \to 0^+$ limits, IEEE-754 round-half-to-even equivalence
    with PyTorch's `round()` straight-through detach trick (including the tie at $t = 0$), the
    stochastic sigmoid under centered logistic noise $\mathcal{L}(0, s)$, uniform inverse-CDF logit
    sampling, binary Gumbel-Max equivalence, and two-temperature Bernoulli variance annealing
    (Sections 3.1–3.2, Appendix A).
  - The CONGA adaptive penalty rule, variational minimality, tangent–normal orthogonal step
    decomposition (explaining step-size $\lambda$ and exponent $\nu$ insensitivity of the normal
    restoration step), affine and Lipschitz-gradient violation contraction bounds, the Adaptive
    Gradient Ascent (AGA) comparison rule and Cauchy–Schwarz collinearity characterization of
    $r_1 \le r_2$, exponential moving average (EMA) gradient smoothing, and exact constrained global
    maximization of the 2D continuous circular benchmark (Section 3.3, Appendix B).
  - End-to-end Algorithm 1 (`CONGA`) individual state transitions and multi-epoch rollouts, elitist
    top-$k$ and top-20% population selection, proportional $\mu$-interval expansion
    $[\mu_{\min} / \mathrm{frac}, \mu_{\max} \cdot \mathrm{frac}]$, and multi-generation directed
    evolutionary monotonicity (Section 3.4, Algorithm 1, Sections 4.2–4.3).
  - The general 0–1 Knapsack Problem (`0–1 KP`) on `EuclideanSpace ℝ ι`, exact penalty and
    straight-through gradient specializations, one-step and iterated CONGA capacity-violation
    contraction (including single-step feasibility restoration for $\mu \ge 1$), the Section 4.1
    benchmark evaluation metrics (`acc` and `time`), the Appendix C `shortfall` metric (including
    infeasibility certification for negative-shortfall binary packings), and concrete 2-item and
    4-item capacity-20 knapsack benchmark witnesses (Section 4, Appendix C).
- **Empirical / hardware-dependent material outside deductive theorem scope**:
  - Wall-clock GPU execution times on Intel Xeon / Tesla T4 hardware, stochastic empirical accuracy
    curves across external 31-instance benchmark files, and heuristic narrative remarks on genetic
    interbreeding in Section 4 and Appendix C are empirical experimental reports rather than formal
    mathematical propositions.

## Module Structure & Section Mapping

| Module | Paper Sections Covered | Core Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2401_06834.lean` | All sections | Top-level umbrella re-exporting all five paper modules |
| `Papers/arxiv_2401_06834/PenaltyLoss.lean` | Section 3 (Eqs. (1)–(2)), Section 3.3, Appendix B (Eq. (8)) | Allowed/forbidden regions, `posPartPenalty`, `penaltyLoss`, `binarySet`, exact finite-domain penalty threshold, small-$\gamma$ escape, $C^1$ smoothness ($\nu > 1$), $\nu = 1$ cusp, 2-item knapsack witnesses |
| `Papers/arxiv_2401_06834/HotStochasticSigmoid.lean` | Section 3.1 (Eq. (3)), Section 3.2 (Eqs. (4)–(5)), Appendix A | `heaviside`, vanishing composite gradient, `hotSigmoid`, $\tau \to 0^+$ limits, `roundHalfToEven`, `straightThroughSigmoid` multivariate chain rule, logistic & Gumbel stochastic sigmoid laws |
| `Papers/arxiv_2401_06834/AdaptiveGradient.lean` | Section 3.3 (Eq. (6)), Algorithm 1, Appendix B (Eqs. (8)–(12), Figs. 7–10) | `congaGamma`, `congaGammaEps`, `congaStep`, Taylor contraction, tangent–normal decomposition, affine & smooth descent bounds, `agaGamma` & Cauchy–Schwarz collinearity, `emaSeq`, 2D circular benchmark |
| `Papers/arxiv_2401_06834/DirectedEvolution.lean` | Section 3.2, Section 3.4, Algorithm 1, Sections 4.1–4.3 | Two-temperature Bernoulli variance annealing, `hardActivate`/`softActivate`, `CongaIndividual`, `congaEpochStep`, `congaRunEpochs`, top-$k$/top-20% selection, proportional $\mu$-interval expansion, `congaEvolution` |
| `Papers/arxiv_2401_06834/Knapsack.lean` | Section 2, Section 3, Section 4 (Eq. (7)), Appendix C (Tables 2–6) | `knapsackObj`, `knapsackConstr`, `knapsackOptVal`, exact penalty & straight-through bridges, CONGA affine capacity contraction, `benchmarkAccuracy`, `meanSolveTime`, `knapsackShortfall`, 4-item capacity-20 witness |
