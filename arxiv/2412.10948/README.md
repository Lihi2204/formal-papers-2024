# Formalization of *Generative Modeling with Diffusion* (`arXiv:2412.10948v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2412.10948v2`), together with compiling
counterexamples and amended statements in `Papers/arxiv-2412.10948/TimeDiscretization.lean`.

### 1. Appendix B, Algorithm 3 (Time Discretization, lines 467–478): Step-Size Inversion Formula

- **Compiled statement (`main.tex`, lines 467–478)**:
  To prescribe equally spaced noise levels $\beta_n = \beta_1 + \frac{\beta_N - \beta_1}{N - 1}(n - 1)$
  ($1 \le n \le N$, $0 < \beta_1 < \beta_N < 1$) for the schedule $\beta(t) = \sqrt{1 - e^{-2t}}$
  from Section 2.1, Algorithm 3 sets
  $$\Delta t_n = -\frac{1}{2}\ln(1 - \beta_n), \qquad t_n = \sum_{k=1}^n \Delta t_k.$$
- **Note**:
  Inverting $\beta_n = \sqrt{1 - e^{-2t_n}}$ yields the cumulative time
  $t_n = -\frac{1}{2}\ln(1 - \beta_n^2)$ rather than the step increment
  $\Delta t_n = -\frac{1}{2}\ln(1 - \beta_n)$ (the exponent $2$ on $\beta_n$ is omitted and the
  cumulative-time formula is assigned to $\Delta t_n$ before summation). At $n = 1$,
  $t_1 = -\frac{1}{2}\ln(1 - \beta_1)$ gives $\beta(t_1) = \sqrt{1 - e^{-2t_1}} = \sqrt{\beta_1}
  \ne \beta_1$ for every $0 < \beta_1 < 1$.
- **Compiling counterexample**:
  `Papers.arxiv_2412_10948.betaSchedule_algo3Time_one` and
  `Papers.arxiv_2412_10948.betaSchedule_algo3Time_one_ne` in
  `Papers/arxiv-2412.10948/TimeDiscretization.lean` prove that for every $N \in \mathbb{N}$,
  $0 < \beta_1 < 1$, and $\beta_N \in \mathbb{R}$,
  $$\beta(t_1^{\mathrm{algo3}}) = \sqrt{\beta_1} \ne \beta_1.$$
- **Formalized statement**:
  Defining cumulative times $t_0 = 0$ and $t_n = -\frac{1}{2}\ln(1 - \beta_n^2)$ for $1 \le n \le N$
  (`repairedScheduleTime`) with positive increments $\Delta t_n = t_n - t_{n-1}$
  (`repairedScheduleStepSize`, `repairedTimeGrid`) recovers the target schedule $\beta(t_n) = \beta_n$
  for every $1 \le n \le N$ (`repairedTimeGrid_beta_eq`) whenever $N \ge 2$ and
  $0 < \beta_1 < \beta_N < 1$.

### 2. Appendix B (Time Discretization, line 466): Monotonicity of $\Delta t_n$ at $n = 1$

- **Compiled statement (`main.tex`, line 466)**:
  The text states that under the linear-$\beta$ discretization scheme, "$\Delta t_n$ increases with
  respect to $n$."
- **Note**:
  While the literal Algorithm 3 expression $\Delta t_n^{\mathrm{algo3}} = -\frac{1}{2}\ln(1 - \beta_n)$
  is strictly increasing on $1 \le n \le N$ (`strictMonoOn_algo3StepSize`), for the repaired
  cumulative-time discretization $t_n = -\frac{1}{2}\ln(1 - \beta_n^2)$, $\Delta t_n = t_n - t_{n-1}$
  is always strictly increasing for $2 \le n \le N$ (`strictMonoOn_repairedScheduleStepSize_ge_two`),
  whereas the initial comparison $\Delta t_1 < \Delta t_2$ can fail when $\beta_1$ is large relative
  to the spacing $h = (\beta_N - \beta_1)/(N - 1)$.
- **Compiling counterexample**:
  `Papers.arxiv_2412_10948.repairedScheduleStep2_lt_step1_witness` in
  `Papers/arxiv-2412.10948/TimeDiscretization.lean` proves that for the valid parameters
  $(N, \beta_1, \beta_3) = (3, 1/2, 3/4)$ ($N \ge 3$ and $0 < \beta_1 < \beta_3 < 1$),
  $$\Delta t_2 < \Delta t_1.$$
- **Sharp characterization**:
  For $N \ge 3$ and $0 < \beta_1 < \beta_N < 1$,
  `Papers.arxiv_2412_10948.repairedScheduleStep1_lt_step2_iff` proves that
  $\Delta t_1 < \Delta t_2$ holds if and only if
  $\beta_1^2(1 - \beta_1^2) < 2\beta_1 h + h^2$ where $h = (\beta_N - \beta_1)/(N - 1)$; in
  particular, $\beta_1 \le h$ suffices (`repairedScheduleStep1_lt_step2_of_le`), yielding strict
  monotonicity across all $1 \le n \le N$.

## Source & Attribution

- **Title**: *Generative Modeling with Diffusion*
- **Author(s)**: Justin Le
- **Copyright**: Copyright © 2025 Justin Le (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10948 (`arXiv:2412.10948v2`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical results, constructions, and algorithms of Justin Le,
*"Generative Modeling with Diffusion"* (`arXiv:2412.10948v2`), entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

- **Formalized mathematical content**:
  - Continuous forward Ornstein–Uhlenbeck noise schedules $\gamma(t) = e^{-t}$ and
    $\beta(t) = \sqrt{1 - e^{-2t}}$, their analytic and asymptotic limits as $t \to \infty$, and
    discrete time grids $\{t_n\}_{n=0}^N$ (`Schedule.lean`).
  - Linear-$\beta$ time discretization (Appendix B, Algorithm 3), exact discrepancy witness for the
    literal step-size formula, and repaired cumulative-time discretization with sharp monotonicity
    analysis (`TimeDiscretization.lean`; see `## Formalization Notes`).
  - Deterministic Paley–Wiener–Zygmund integral Gaussian law and Itô–Wiener isometry (Appendix A,
    Lemma 1), deterministic drift ODE uniqueness, pathwise 1D and $d$-dimensional solution and
    uniqueness of the Ornstein–Uhlenbeck SDE $\mathrm{d}\mathbf{X}_t = -\mathbf{X}_t\,\mathrm{d}t +
    \sqrt{2}\,\mathrm{d}\mathbf{B}_t$, stochastic-integral kernel representation, exact Gaussian
    marginals, random initial samples, and asymptotic weak convergence to
    $\mathcal{N}(\mathbf{0}, \mathbf{I})$ (Section 2.1, Proposition 1) (`OrnsteinUhlenbeck.lean`).
  - Discrete-time forward Markov recursion, joint mutual independence (`iIndepFun`) of the
    standardized step innovations $\mathbf{Z}_1, \ldots, \mathbf{Z}_N \sim
    \mathcal{N}(\mathbf{0}, \mathbf{I})$ of `forwardOUMulti`, and pathwise agreement with
    `forwardChainMulti` across a `TimeGrid` (Section 2.2, Corollary 1) (`ForwardRecursion.lean`).
  - Reverse diffusion posterior mean $\overline{\mu}$ and variance $\overline{\sigma}_n^2$,
    completing-the-square Bayes Gaussian density identity (Appendix C), regular conditional
    distribution disintegration in 1D, on `EuclideanSpace ℝ (Fin d)`, and directly along
    `forwardOUMulti` and `forwardChainMulti`, boundary behavior at $n = 0$, and reverse sampling
    step law (Section 2.3, Proposition 2) (`ReverseDiffusion.lean`).
  - Noise inversion, unconditional standard-normal target law, algebraic equivalence of
    initial-state and noise-prediction parameterizations of $\overline{\mu}$ (Section 3.1),
    forward trajectory alignment with `forwardChainMulti`, MSE loss and gradient descent step
    (Section 3.2, Algorithm 1), and reverse diffusion generating rollout with exact-noise recovery
    at $n = 0$ and single-step Gaussian law (Section 3.3, Algorithm 2) (`TrainingGeneration.lean`).
  - Binary precision, recall, harmonic mean, $F_1$ score, harmonic-mean bounds, exact
    fixed-test-set precision--recall--$F_1$ comparison characterizations, and dataset fraud
    prevalence (`492 / 284807 ≈ 1.73 × 10⁻³`) (Section 4) (`ClassificationMetrics.lean`).
- **Non-theorem empirical scope boundary**:
  Empirical neural-network training runs, PyTorch/XGBoost/Random Forest/UMAP experiments, reported
  empirical classifier benchmark tables (`Tables 1–2`), and illustrative trajectory/clustering
  plots (`Figures 1–5`) are non-theorem empirical material; Section 4's metric definitions,
  harmonic-mean inequalities, fixed-test-set comparison characterizations, and dataset prevalence
  are formalized in `ClassificationMetrics.lean`.

## Module Map

| Module | Paper Sections / Results |
|:--- |:--- |
| `Papers/arxiv-2412.10948.lean` | Public umbrella exporting all seven modules |
| `Papers/arxiv-2412.10948/Schedule.lean` | Sections 2.1–2.2, Appendix C (`gammaSchedule`, `betaSchedule`, `TimeGrid`) |
| `Papers/arxiv-2412.10948/TimeDiscretization.lean` | Appendix B, Algorithm 3 (`linearBetaSchedule`, `algo3Time`, `repairedTimeGrid`) |
| `Papers/arxiv-2412.10948/OrnsteinUhlenbeck.lean` | Section 2.1, Appendix A (Lemma 1, drift ODE, $\mathbb{R}^d$ SDE & Proposition 1, weak convergence) |
| `Papers/arxiv-2412.10948/ForwardRecursion.lean` | Section 2.2, Corollary 1 (discrete Markov recursion, joint `iIndepFun` innovations, chain bridge) |
| `Papers/arxiv-2412.10948/ReverseDiffusion.lean` | Section 2.3, Appendix C (Proposition 2, Bayes density, `condDistrib` disintegration) |
| `Papers/arxiv-2412.10948/TrainingGeneration.lean` | Sections 3.1–3.3, Algorithms 1–2 (parameterizations, MSE loss, forward/reverse rollouts) |
| `Papers/arxiv-2412.10948/ClassificationMetrics.lean` | Section 4 (`ConfusionCounts`, precision/recall/$F_1$, fixed-test-set tradeoffs, dataset prevalence) |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2412_10948'
lake exe axioms --module 'Papers.arxiv_2412_10948'
```
