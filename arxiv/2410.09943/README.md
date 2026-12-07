# Dynamic Estimation of Learning Rates Using a Non-Linear Autoregressive Model (`arXiv:2410.09943v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ramin Okhrati, *Dynamic Estimation of Learning Rates Using a Non-Linear
Autoregressive Model* (`arXiv:2410.09943v2`).

## Formalization Notes

The notes below record four mathematical discrepancies identified in the compiled source of Ramin
Okhrati, *Dynamic Estimation of Learning Rates Using a Non-Linear Autoregressive Model*
(`arXiv:2410.09943v2`), together with the corresponding counterexamples in
`Papers/arxiv_2410_09943/ErrataCounterexamples.lean` and the amended hypotheses proved in
`Papers/arxiv_2410_09943/`.

### 1. Assumption 1(a) vs. Momentum Update Rule in Theorem 5 and Proposition 7

- **Compiled location**: Section 3.2, Theorem 5 (`sections/nlar_aglorithms.tex`, lines 173–187) and
  Proposition 7 (`sections/nlar_aglorithms.tex`, lines 264–277).
- **Note**: Both Theorem 5 and Proposition 7 open with *"Suppose that Assumptions 1, ..."* (resp.
  *"Suppose that Assumption 1 is satisfied"*), while also prescribing the momentum parameter update
  $\theta_{t+1}(d) = \theta_t(d) + \rho_t(d) v_t(d) - \gamma(d) f(\partial L_t / \partial \theta_t(d)) + \sigma_t(d) \varepsilon_{t+1}(d)$
  (Eq. (7)). Part (a) of Assumption 1 (lines 16–17) simultaneously requires the momentum-free update
  $\theta_{t+1}(d) = \theta_t(d) - \gamma(d) f(\partial L_t / \partial \theta_t(d)) + \sigma_t(d) \varepsilon_{t+1}(d)$
  (Eq. (2)). Subtracting the two equations forces $\rho_t(d) v_t(d) = 0$ almost surely at every
  step, excluding non-zero momentum trajectories.
- **Counterexample**: `Papers.arxiv_2410_09943.errata_basicUpdate_conflicts_with_momentumUpdate`
  constructs an adapted momentum trajectory on the infinite-product uniform probability space
  satisfying Assumption 1(b)–(c), Assumption 2, Assumption 3, Eq. (7), Eq. (8), Eq. (9), and
  $\rho_0(0) v_0(0) \neq 0$, for which Assumption 1(a) (`HasNlarBasicUpdate`) is false.
- **Formal repair**: `Papers.arxiv_2410_09943.th_momentum` assumes Assumption 1(b)–(c)
  (`IsNlarNoise`, `IsEventuallyNonzeroGrad`) together with `HasNlarMomentumUpdate`;
  `Papers.arxiv_2410_09943.prop_nlarsm` assumes Assumption 1(b) (`IsNlarNoise`) together with
  `HasNlarSimpleMomentumUpdate`.

### 2. Non-Vanishing Gradient Mapping $f(x) \neq 0$ ($x \neq 0$) in Theorems 4–5 and $b \neq 0$ in Definition 6

- **Compiled location**: Section 3, Eq. (2) (`sections/nlar_aglorithms.tex`, line 10), Theorem 4
  (lines 67–70), Theorem 5 (lines 173–187), and Definition 6 (lines 209–214).
- **Note**:
  1. Line 10 states *"$f$ is any real-valued function"*, and Assumptions 1–3 impose no non-vanishing
     condition on $f$. If $f(x) = 0$ at non-zero gradient values (e.g., $f \equiv 0$), then for
     $\partial L_t / \partial \theta_t(d) \neq 0$, Eq. (3) gives
     $\sigma_t(d) = \min(c_t(d), |f(\partial L_t / \partial \theta_t(d))|) = 0$. In classical real
     arithmetic, $\sigma_s(d) = 0$ makes $(\sigma_s(d))^{-1}$ and $(\sigma_s(d))^{-2}$ in Eq. (5)
     and Eq. (10) undefined by division by zero, the lower bound
     $((\sigma_s(d))^{-1} f(\partial L_s / \partial \theta_s(d)))^2 \ge 1$ in the proof of
     Theorem 4 (`sections/appendix.tex`, lines 84–92) fails, and the trajectory
     $\theta_{t+1}(d) = \theta_t(d)$ is independent of $\gamma(d)$ (evaluating to constants
     $\neq \gamma(d)$ whenever $0^{-1} = 0$).
  2. Similarly, Definition 6 (line 213) requires $c > 0$, $0 \le \rho \le 1$, and $k > 0$, while
     leaving the global clipping constant $b \in \mathbb{R}$ unrestricted. For $b = 0$,
     $f^\star \equiv 0$ in Eq. (12), so $\sigma_t(d) = 0$ whenever
     $\partial L_t / \partial \theta_t(d) \neq 0$; in classical arithmetic $(\sigma_s(d))^{-2}$ in
     Eq. (10) is undefined by division by zero, the trajectory $\theta_t(d)$ is independent of
     $\gamma(d)$, and with $0^{-1} = 0$ the estimate $\hat{\zeta}_{t+1}(d)$ remains identically
     $\lambda_0$ for any $\gamma(d) \neq \lambda_0$.
- **Counterexamples**:
  - `Papers.arxiv_2410_09943.errata_vanishing_f_breaks_th_main` exhibits a uniform-noise model
    satisfying Assumptions 1, 2, and 3 with $f \equiv 0$, $k'_t = 0$, $k_t = 1$, and $\gamma(0) = 1$
    where $\sigma_t(0) = 0$ and `nlarBasicEstimator` is identically $0$.
  - `Papers.arxiv_2410_09943.errata_zero_b_breaks_nlarcm` and
    `Papers.arxiv_2410_09943.errata_zero_b_nlarcm_nonconvergent` exhibit a uniform-noise `Nlarcm`
    trajectory with $b = 0$, $\lambda_0 = 1/2$, and $\gamma(0) = 1$ satisfying all other conditions
    of Definition 6 where `nlarMomentumEstimator` stays identically $1/2$ and does not converge to
    $\gamma(0) = 1$.
- **Formal repair**: `th_main` and `th_momentum` include the non-vanishing condition
  `partialDeriv L d (θ t ω) ≠ 0 → F t ω d ≠ 0` (`f x ≠ 0` for `x ≠ 0` in `th_main_scalar` and
  `th_momentum_scalar`), and `nlarcm_converges` and `nlarc_converges` require `b ≠ 0`.

### 3. Boundary Value $|x| = B'$ in Elementwise Lower Clipping (Eq. (15)) and Proposition 7

- **Compiled location**: Section 3.2, Proposition 7 (`sections/nlar_aglorithms.tex`, line 266),
  Eq. (15) (`sections/nlar_aglorithms.tex`, line 285), and Definition 8
  (`sections/nlar_aglorithms.tex`, lines 288–294).
- **Note**: Eq. (15) defines
  $$cl^{(B')}(x) = x \mathbf{1}_{\{|x| > B'\}} + \mathrm{sign}(x) B' \mathbf{1}_{\{|x| < B'\}},$$
  with strict inequalities in both indicators. At $|x| = B'$, both indicators vanish so
  $cl^{(B')}(\pm B') = 0$, violating the uniform positive lower bound required by Proposition 7
  (for example, on $\mathcal{D} = \{0, 1\}$ with $\nabla L = (1, \sqrt{3})$ and $b = 2 B' > B' > 0$,
  $f^\star_0(\nabla L) = B'$). In addition, Proposition 7 states the strict inequality
  $0 < B' < |f(\partial L_t / \partial \theta_t(d))| \le B$, whereas lower-clipped values satisfy
  the non-strict bound $|cl^{(B')}(x)| \ge B'$ whenever $|x| \le B'$.
- **Counterexample**: `Papers.arxiv_2410_09943.errata_rawLowerClip_vanishes_at_boundary` shows for
  every $B' > 0$, $b = 2 B'$, and $g = (1, \sqrt{3})$ that `globalClip b g 0 = B'` and
  `rawLowerClip B' (globalClip b g 0) = 0`, whereas `lowerClip B' (globalClip b g 0) = B'`.
- **Formal repair**: `Papers.arxiv_2410_09943.lowerClip` returns $\pm B'$ for $|x| < B'$ and $x$
  for $|x| \ge B'$ (agreeing with `rawLowerClip` away from $|x| = B'$ by
  `lowerClip_eq_rawLowerClip_of_abs_ne`), and `Papers.arxiv_2410_09943.prop_nlarsm` uses the
  non-strict lower bound $0 < B' \le |F_t(d)| \le B$.

### 4. Filtration Index in Noise Independence in Definitions 6 and 8

- **Compiled location**: Section 3.2, Definition 6 (`sections/nlar_aglorithms.tex`, line 211) and
  Definition 8 (`sections/nlar_aglorithms.tex`, line 290).
- **Note**: Both definitions assume that for each $t \ge 0$, $\varepsilon_{t+1}(d)$ is
  *"independent from all $\mathfrak{F}_s$, $s \ge 0$, and uniformly distributed with zero mean and
  variance of $1$"*, where Section 2 (`sections/notation.tex`, line 20) defines $\mathfrak{F}_s$ as
  the $\sigma$-algebra generated by $(\theta_u(d'))_{0 \le u \le s}$. Since $\theta_{t+1}(d)$ is
  $\mathfrak{F}_{t+1}$-measurable and the noise scale is non-zero, $\varepsilon_{t+1}(d)$ is itself
  $\mathfrak{F}_{t+1}$-measurable; being independent of $\mathfrak{F}_{t+1}$ forces
  $\mathrm{Var}(\varepsilon_{t+1}(d)) = 0$, contradicting unit variance.
- **Counterexamples**: `Papers.arxiv_2410_09943.errata_measurable_and_indep_implies_zero_variance`
  and `Papers.arxiv_2410_09943.errata_all_time_indep_contradicts_nlarsm` prove that any trajectory
  on `nlarNaturalFiltration` with non-zero noise scale and unit-variance uniform noise cannot
  satisfy independence of $\varepsilon_1(d)$ from all $\mathfrak{F}_s$ ($s \ge 0$).
- **Formal repair**: Consistent with Assumption 1(b), `isNlarNoise_of_hasLaw_uniform`,
  `nlarcm_converges`, `nlarsm_converges`, `nlarc_converges`, and `nlars_converges` require
  $\varepsilon_{t+1}(d)$ to be independent of $\mathfrak{F}_t$.

## Source & Attribution

- **Title**: *Dynamic Estimation of Learning Rates Using a Non-Linear Autoregressive Model*
- **Author(s)**: Ramin Okhrati
- **Copyright**: Copyright © 2024 Ramin Okhrati (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09943 (`arXiv:2410.09943v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: Covers the mathematical notation, stochastic update rules,
  clipping operators, adaptive learning-rate estimators, Assumptions 1–3, Algorithms 1–3 (`Nlarb`,
  `Nlarcm`, `Nlarsm`), Theorem 4, Theorem 5, Definition 6, Proposition 7, Definition 8,
  Remark 9(a) (`Nlarc`, `Nlars`), and Appendix B proofs in Sections 2–3 and Appendix B of
  `arXiv:2410.09943v2`, together with multi-dimensional non-convex uniform-noise models on `Fin 2`.
- **Statement repairs**: Four boundary and hypothesis adjustments needed for mathematical validity
  of Theorem 4, Theorem 5, Definition 6, Proposition 7, and Definition 8 are documented with
  counterexamples in `## Formalization Notes` and `ErrataCounterexamples.lean`.
- **Empirical boundary**: Empirical neural-network and reinforcement-learning benchmark experiments,
  hyperparameter sensitivity plots, and literature review summaries (Sections 4–5 and Appendices A,
  C–E) contain no mathematical theorems and are outside formalization scope.

## Module Map (`namespace Papers.arxiv_2410_09943`)

| Module | Contents & Key Declarations |
|:--- |:--- |
| `Basic.lean` | Coordinate partial derivatives (`partialDeriv`, `stronglyMeasurable_partialDeriv_comp`), natural parameter filtration (`nlarNaturalFiltration`), global norm clipping (`globalClip`), elementwise lower clipping (`lowerClip`, `rawLowerClip`), noise scale (`noiseMag`), estimators (`nlarBasicEstimator`, `nlarMomentumEstimator`, `nlarSimpleMomentumEstimator`) and decompositions, momentum schedules (`nlarMomentumAux`, `nlarSimpleMomentumAux`, `nlarMomentumWeight`), and Assumptions 1–3 (`IsNlarNoise`, `IsEventuallyNonzeroGrad`, `HasNlarBasicUpdate`, `HasNlarMomentumUpdate`, `HasNlarSimpleMomentumUpdate`, `HasNlarVelocityRecurrence`, `HasNoiseScaleSummable`, `HasEstimatorRegularity`, `HasMomentumDecay`, `HasSimpleMomentumDecay`). |
| `MartingaleAveraging.lean` | Square-integrable martingale-difference SLLN (`ae_tendsto_inv_mul_sum_martingaleDiff_zero`), stopped-truncation averaging for adapted integrands times conditionally centered noises (`ae_tendsto_inv_mul_sum_adapted_mul_noise_zero`), Kronecker `Finset.range (t + 1)` bridge (`tendsto_inv_mul_sum_range_succ_zero_of_summable_div`), and Cesàro ratio convergence (`tendsto_ratio_of_cesaro_limits`). |
| `Convergence.lean` | Theorem 4 (`th_main`, `th_main_scalar`), Theorem 5 (`th_momentum`, `th_momentum_scalar`), and Proposition 7 (`prop_nlarsm`, `prop_nlarsm_scalar`). |
| `Algorithms.lean` | Basic gradient descent (`gdStep`, `gdIter`), iterative state recurrences for Algorithms 1–3 (`nlarbRun`, `nlarcmRun`, `nlarsmRun`) with loop-invariant estimator equivalences (`nlarbRun_rate_eq`, `nlarcmRun_rate_eq`, `nlarsmRun_rate_eq`), and uniform-noise law verification (`isNlarNoise_of_hasLaw_uniform` on `TauCeti.Probability.uniformMeasure (-√3) (√3)`). |
| `OptimizerConsistency.lean` | Adaptive rate sequences (`nlarMomentumRateSeq`, `nlarSimpleMomentumRateSeq`), Section 3.2's alternative minimum-velocity momentum schedule (`nlarMinMomentumWeight`, `hasMomentumDecay_of_min_schedule`), consistency of Definition 6 `Nlarcm` (`nlarcm_converges`) and Definition 8 `Nlarsm` (`nlarsm_converges`), and Remark 9(a) zero-momentum `Nlarc` / `Nlars` consistency (`nlarc_converges`, `nlars_converges`). |
| `UniformModels.lean` | Concrete 2D smooth non-convex loss (`nonconvexLoss`, `not_convexOn_nonconvexLoss`), infinite-product uniform probability space (`prodUnifMeasure`), and non-zero momentum joint-satisfiability models (`nlarcm_nonvacuous_model`, `nlarsm_nonvacuous_model`). |
| `ErrataCounterexamples.lean` | Verified counterexamples for all four items in `## Formalization Notes` (`errata_basicUpdate_conflicts_with_momentumUpdate`, `errata_vanishing_f_breaks_th_main`, `errata_zero_b_breaks_nlarcm`, `errata_zero_b_nlarcm_nonconvergent`, `errata_rawLowerClip_vanishes_at_boundary`, `errata_measurable_and_indep_implies_zero_variance`, `errata_all_time_indep_contradicts_nlarsm`). |
