# Early Detection of Treatment's Side Effect: A Sequential Approach (`arXiv:2401.13760v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiayue Wang and Ben Boukai, *"Early Detection of Treatment's Side Effect: A
Sequential Approach"* (`arXiv:2401.13760v2`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems or unproved hypotheses.

## Formalization Notes

The notes below record mathematical notation and boundary discrepancies encountered while
formalizing Jiayue Wang and Ben Boukai, *"Early Detection of Treatment's Side Effect: A Sequential
Approach"* (`arXiv:2401.13760v2`, compiled files `1-d_c.tex`, `fig1.tex`, and `drnr.tex`) in Lean 4,
together with the corresponding machine-checked counterexamples and repairs.

### 1. Normal-Quantile Convention and `α + β ≠ 1` Condition in `(8)`, `(33)`, `(34)`, Lemma 1, and Lemma 2

- **Compiled source locations**:
  - `1-d_c.tex:355–361` (Equations `(8)` and `(9)` and definition $z_p := \Phi^{-1}(p)$)
  - `1-d_c.tex:634–639` (Equations `(33)` and `(34)`)
  - `1-d_c.tex:642–648` and `890–906` (Lemma 1 and its proof)
  - `1-d_c.tex:910–950` (Lemma 2, Equation `(42)`, and line `941`)

- **Source statement vs. quantile convention**:
  Line `361` defines $z_p := \Phi^{-1}(p)$ for $p \in (0, 1)$, i.e., the lower $p$-quantile of the
  standard normal cumulative distribution function $\Phi$. Under that convention:
  1. Equation `(9)` (`1-d_c.tex:359`) already writes $z_{1-\alpha} = \Phi^{-1}(1-\alpha)$
     literally (`optimalCriticalValueApprox`), whereas Equation `(8)` (`1-d_c.tex:355`) pairs
     $z_{1-\alpha}$ with $z_\beta$ (rather than $z_{1-\beta}$; cf. Schader and Schmid, 1989, cited
     in Footnote 2), and Equations `(33)` and `(34)` (`1-d_c.tex:634, 638`) write $z_\alpha$ and
     $z_\beta$.
  2. In Equation `(33)` (`1-d_c.tex:634`), because $z_{1-p} = -z_p$ for $p \in (0, 1)$ and the
     linear combination is squared, the literal lower-quantile formula
     `localSampleSize` (= `literalLocalSampleSize`) coincides identically with the upper-critical-value
     square for all $\alpha, \beta \in (0, 1)$.
  3. In Lemma 1 (`1-d_c.tex:642–648`), $N^*_\delta \to \infty$ as $\delta \to 0^+$ requires that the
     leading $1 / \delta$ coefficient in `(33)` be nonzero, which holds if and only if
     $\alpha + \beta \neq 1$. Whenever $\alpha + \beta = 1$ (for instance at $\alpha = \beta = 1/2$,
     where $\alpha, \beta \in (0, 1)$ satisfy all stated error-level bounds `(6)`–`(7)`),
     $z_\alpha + z_\beta = \Phi^{-1}(\alpha) + \Phi^{-1}(1 - \alpha) = 0$, cancelling the
     $1 / \delta$ divergence in `(33)` so $N^*_\delta \not\to \infty$.
  4. In Lemma 2 (`1-d_c.tex:913–918, 926–941`), using the lower quantile $z_\alpha = \Phi^{-1}(\alpha)$
     literally in `(34)` gives $A_\delta = z_\alpha = \Phi^{-1}(\alpha)$ at $\theta = \theta_0$,
     for which the normal-approximation limit on line `927` evaluates to
     $$1 - \Phi(\Phi^{-1}(\alpha)) = 1 - \alpha$$
     rather than $\alpha$ (which differs from $\alpha$ for every $\alpha \in (0, 1) \setminus \{1/2\}$,
     including $\alpha = 0.05$ throughout Figures 2–3 and Tables 1–4). By contrast, using
     $z_{1-\alpha} = \Phi^{-1}(1 - \alpha)$ in `(9)` and `(34)` (and $z_{1-\beta} = \Phi^{-1}(1-\beta)$
     in `(8)`) reproduces $1 - \Phi(z_{1-\alpha}) = \alpha$ on line `941` as well as every numerical
     value reported in Figures 2–3 and Tables 1–4 ($\delta = 0.5, 0.25, 0.2, 0.1, 0.05, 0.01$ giving
     $N^*_\delta = 584, 2162, 3321, 12811, 50269, 1236886$ and
     $k^*_\delta = 47, 159, 239, 878, 3358, 80848$), and likewise matches the signs in Section 4
     (`N^* = 19821, k^* = 115` and `N^* = 20934, k^* = 52`).
  5. Because the local alternative is $\theta_1 = \theta_0(1 + \delta)$ under $H_1 : \theta_1 > \theta_0$
     (`1-d_c.tex:306, 347, 632`), the limit $\delta \to 0$ is taken from above ($\delta \to 0^+$,
     `𝓝[>] 0`).

- **Machine-checked counterexamples and repair**:
  - `Papers.arxiv_2401_13760.optimalCriticalValueApprox` (`Defs.lean`) implements `(9)` literally with
    $z_{1-\alpha} = \Phi^{-1}(1 - \alpha)$, and `Papers.arxiv_2401_13760.localSampleSize`
    (`= literalLocalSampleSize`) implements `(33)` literally with $z_\alpha, z_\beta$.
  - `Papers.arxiv_2401_13760.literalSampleSizeApprox` and
    `Papers.arxiv_2401_13760.literalLocalCriticalValue` (`Defs.lean`) provide the literal
    lower-quantile transcriptions of `(8)` and `(34)` alongside the repaired definitions
    `Papers.arxiv_2401_13760.optimalSampleSizeApprox` and
    `Papers.arxiv_2401_13760.localCriticalValue`.
  - Counterexamples in `LocalAsymptotics.lean`
    (`Papers.arxiv_2401_13760.errata_literalSampleSizeApprox_symmetric_eq_zero`,
    `Papers.arxiv_2401_13760.errata_not_tendsto_literalSampleSizeApprox_local`,
    `Papers.arxiv_2401_13760.errata_literalLocalSampleSize_half_eq_zero`,
    `Papers.arxiv_2401_13760.errata_not_tendsto_localSampleSize_of_add_eq_one`, and
    `Papers.arxiv_2401_13760.errata_tendsto_literalLocalCriticalValue_power_eq_one_sub`) verify on
    the canonical binomial / Bernoulli-sequence model that:
    1. in `(8)`, for any $\alpha = \beta \in (0, 1/2)$ and $(\theta_0, \theta_1) = (1/4, 3/4)$,
       the literal formula gives $N^* = 0$ (where no $k \in \mathbb{N}$ can meet `(6)`–`(7)`
       since $\tilde{\alpha} + \tilde{\beta} = 1 > 2\alpha$, whereas the amended formula gives
       $N^* > 0$ for $\alpha \le 1/4$), and along $\theta_1 = \theta_0(1 + \delta)$ literal
       `(8)` fails to diverge to $+\infty$ as $\delta \to 0^+$ for any $\alpha \in (0, 1/2)$
       and $\theta_0 \in (0, 1)$;
    2. at $\alpha = \beta = 1/2 \in (0, 1)$, $N^*_\delta = 0$ for all $\delta > 0$, and more
       generally whenever $\alpha + \beta = 1$, $N^*_\delta \not\to \infty$ as $\delta \to 0^+$; and
    3. for every $\alpha, \beta \in (0, 1/2)$ and $\theta_0 \in (0, 1)$, the literal lower-quantile
       critical value `(34)` yields limiting boundary power $1 - \alpha \neq \alpha$ at
       $\theta = \theta_0$.
  - Lemma 1, Lemma 2, and Theorems 3–5 (and Wald CI convergence) are proved along $\delta \to 0^+$
    (`𝓝[>] (0 : ℝ)`) under the sharp condition $\alpha, \beta, \theta_0 \in (0, 1)$ and
    $\alpha + \beta \neq 1$.

### 2. Finite-Sample Boundary Guards

- **Strict power monotonicity (`1-d_c.tex:343`, `Defs.lean`)**: `1-d_c.tex:343` states strict
  monotonicity of $\mathcal{I}_\theta(k + 1, N - k)$ for $N \ge 1$ and $0 \le k \le N$. At $k = N$,
  $P_\theta(S_N > N) = 0$ identically; accordingly, `strictMonoOn_fixedSamplePower` and
  `strictMonoOn_curtailedSequentialPower` require $k < N$, while `monotoneOn_fixedSamplePower`
  and `monotoneOn_curtailedSequentialPower` hold for all $N, k \in \mathbb{N}$.
- **Strict $\mathrm{ASN}$ savings (`1-d_c.tex:455`, `SequentialTest.lean`)**: `asn_lt_of_lt`
  requires $k + 1 < N$ (when $k + 1 \ge N$, $M_k \ge k + 1 \ge N$ forces $M^* = N$ a.s., so
  $\mathrm{ASN}^*(\theta) = N$), while `asn_le_min` holds for all $N, k \in \mathbb{N}$.
- **Theorem 2 and post-test moment boundaries (`1-d_c.tex:458–471, 580–604`,
  `SequentialTest.lean`, `PostTestMoments.lean`)**: `asn_eq_regularizedIncompleteBeta`,
  `integral_sq_curtailedSampleSize`, and `variance_curtailedSampleSize` require $k \le N$ so that
  $N - k \ge 0$, while `PostTestMoments.lean` makes explicit the sample-size guards $1 \le N$ (or
  $2 \le N$ for $S_{N-2}$ factorial moments) and guards `ℕ` subtraction via integer comparisons
  `(partialSum (N - 1) ω : ℤ) ≤ (k : ℤ) - 1` and `(partialSum (N - 2) ω : ℤ) ≤ (k : ℤ) - 2`.

## Source & Attribution

- **Title**: *Early Detection of Treatment's Side Effect: A Sequential Approach*
- **Author(s)**: Jiayue Wang, Ben Boukai
- **Copyright**: Copyright © 2024 Jiayue Wang, Ben Boukai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13760 (`arXiv:2401.13760v2`); arXiv stat.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, remarks, lemmas, theorems, exact moment identities, local-alternative
asymptotic limits, and case-study decision identities from the compiled paper (`1-d_c.tex`,
`fig1.tex`, and `drnr.tex`) are formalized inside `namespace Papers.arxiv_2401_13760` under
standard Lean axioms:

- **Fixed-sample UMP baseline and incomplete-beta representation (Section 2)**:
  Canonical infinite-product Bernoulli sample space `bernoulliSeqMeasure θ` on `ℕ → ℕ`, cumulative
  counts $S_N \sim \mathcal{B}(N, \theta)$, fixed-sample threshold test $\mathrm{T}_{\mathrm{fix}}$,
  Karlin–Rubin UMP optimality (`isUMPTest_binomialThreshold`), regularized incomplete-beta tail
  representation $\Pi_{\mathrm{T}_{\mathrm{fix}}}(\theta) = \mathcal{I}_\theta(k + 1, N - k)$, power
  monotonicity, Type-I/Type-II error bounds, and normal-approximation sample-size/critical-value
  designs.
- **Curtailed sequential test, negative binomial stopping law, and exact ASN moments (Section 2.1)**:
  Sequential stopping time $M_k = \inf\{n > k : S_n \ge k + 1\}$, curtailed sample size
  $M^* = \min\{M_k, N\}$, curtailed test $\mathrm{T}^*_{\mathrm{seq}}$, Remark 1, Theorem 1
  ($\Pi_{\mathrm{T}_{\mathrm{fix}}}(\theta) = \Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta)$ and
  $(\alpha, \beta)$ error control), Remark 2, negative-binomial law, mean $(k + 1) / \theta$, and
  variance $(k + 1)(1 - \theta) / \theta^2$ of $M_k$, and Theorem 2 giving exact regularized
  incomplete-beta formulas for $\mathrm{ASN}^*(\theta) = E_\theta(M^*)$, $E_\theta((M^*)^2)$, and
  $\mathrm{Var}_\theta(M^*)$.
- **Post-test estimator exact moments (Section 3)**:
  Post-test proportion estimator $\hat{\theta}_{M^*}$ and exact first-moment, second-moment, and
  variance decompositions `(27)`–`(32)`, together with the COVID-19 allergic-reaction
  non-rejection and rejection scenarios of Section 4 (`covidCaseStudy_scenarios`).
- **Local-alternative asymptotics, consistency, and asymptotic normality (Sections 3.1 & 6)**:
  Lemma 1 ($N^*_\delta \to \infty$, $k^*_\delta \to \infty$, $k^*_\delta / N^*_\delta \to \theta_0$
  as $\delta \to 0^+$ under $\alpha + \beta < 1$), Lemma 2 (three-regime limiting power
  $0 / \alpha / 1$), Theorem 3 (asymptotic relative $\mathrm{ASN}$ savings
  $(1 - \theta_0 / \theta)^+$), Theorem 4 (asymptotic unbiasedness, vanishing variance, and
  convergence in probability $\hat{\theta}_{M^*_\delta} \xrightarrow{P} \theta$), Lemma 3
  (Rényi–Anscombe random-index central limit theorem), Theorem 5 (asymptotic normality
  $\sqrt{M^*_\delta}(\hat{\theta}_{M^*_\delta} - \theta) \xrightarrow{D} \mathcal{N}(0, \theta(1 - \theta))$),
  and asymptotic $(1 - \gamma)$ coverage of the Wald confidence interval `(41)`.

Empirical numerical tables and illustrative plots (Figures 2–3 and Tables 1–4) are numerical
evaluations and Monte Carlo illustrations of the proved exact and asymptotic formulas rather than
separate mathematical theorems; see `## Formalization Notes` for formalization notes on the normal-quantile tail
convention in `(8)` and `(34)` and finite-sample boundary guards.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2401_13760/Defs.lean` | Canonical Bernoulli product measure, partial sums, fixed-sample UMP test, normal-approximation designs, sequential stopping time, curtailed test, $\mathrm{ASN}$, post-test estimator, pivot, confidence interval, and Section 4 case-study scenarios |
| `Papers/arxiv_2401_13760/SequentialTest.lean` | Remark 1, Theorem 1, Remark 2, negative-binomial distribution and moments of $M_k$, Theorem 2 (exact $\mathrm{ASN}^*$ and $E_\theta((M^*)^2)$), and shifted negative-binomial reciprocal sums |
| `Papers/arxiv_2401_13760/PostTestMoments.lean` | Indicator decomposition, measurability, $L^q$ boundedness, and exact finite-sample moments and variance `(27)`–`(32)` of $\hat{\theta}_{M^*}$ |
| `Papers/arxiv_2401_13760/LocalAsymptotics.lean` | Normal quantile/critical-value API, Lemma 1, uniform Berry–Esseen binomial tail approximation, fixed-sample Lemma 2, incomplete-beta integer-shift limits, and `## Formalization Notes` counterexamples |
| `Papers/arxiv_2401_13760/PostTestAsymptotics.lean` | Curtailed sequential Lemma 2, Theorem 3 (relative $\mathrm{ASN}$ savings), Theorem 4 (mean, variance, consistency), Lemma 3 (Rényi–Anscombe), Theorem 5 (asymptotic normality), Wald confidence-interval coverage, and joint non-vacuity checks |
