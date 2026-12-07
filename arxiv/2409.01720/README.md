# Ergodicity of Lévy-Driven SDEs with Unbounded Coefficients (`arXiv:2409.01720`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Victoria Knopova and Yana Mokanu, *On ergodic property of the solution to a Lévy-driven SDE* (`arXiv:2409.01720`, `UnbddArxiv2025.tex`). This formalization uses **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders.

## Formalization Notes

This document records mathematical discrepancies identified during the formalization of Victoria Knopova and Yana Mokanu, *On ergodic property of the solution to a Lévy-driven SDE* (`arXiv:2409.01720`, source file `UnbddArxiv2025.tex`). Each item below is verified by a formal counterexample theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2409_01720` and paired with its adjusted formulation.

### 1. Extra $\frac{1}{2}$ Factor in Second-Order Taylor Remainder and $\frac{p}{4}$ vs. $\frac{p}{2}$ Ball Coefficient

- **Source locations (`arXiv:2409.01720`)**:
  - `UnbddArxiv2025.tex:436` (and `:451`): second-order Taylor integral remainder writes $\frac{1}{2} \int_0^1 (1-\theta) k' \cdot D^2 V(x+\theta k) \cdot k \, d\theta$ instead of $\int_0^1 (1-\theta) D^2 V(x+\theta k)[k, k] \, d\theta$.
  - `UnbddArxiv2025.tex:353` (Lemma 1) and `:486–500`: inherits an extraneous factor of $\frac{1}{2}$ (`p/4` in place of `p/2`).
  - `UnbddArxiv2025.tex:395, 541` (Theorem 1, Case 1) and `:407` (Theorem 1, Case 2a): use $\frac{p}{4}$ instead of $\frac{p}{2}$.
  - `UnbddArxiv2025.tex:412` (Theorem 1, Case 2b): uses $\frac{p}{4}$ instead of $\frac{p}{2}$.
- **Formal counterexamples**:
  - `Papers.arxiv_2409_01720.taylor_half_factor_counterexample_sq` and `Papers.arxiv_2409_01720.taylor_half_factor_counterexample_radialLyapunov` (`Papers/arxiv_2409_01720/Counterexamples.lean`) refute the extra $\frac{1}{2}$ factor for $\|y\|^2$ and $V(x) = 1 + \phi(x)^{1/2}$.
  - `Papers.arxiv_2409_01720.lemma1_quarter_ball_counterexample` (`Papers/arxiv_2409_01720/Counterexamples.lean`) shows Lemma 1 fails with $\frac{p}{4}$ for unit jumps orthogonal to $x$ in $\mathbb{R}^2$.
  - `Papers.arxiv_2409_01720.theorem1_case1_quarter_counterexample` (`Papers/arxiv_2409_01720/TheoremCounterexamples.lean`) satisfies every Case 1 hypothesis with `-p*ζ + (p/4)*(C̃^{drift}_+ + (p-2)*C̃^{drift}_-) + C^{big} + C^{large} = -1/6 < 0`, yet $\mathcal{L}V(x) \ge \frac{1}{12}\|x\|^{1/4}$ for large $\|x\|$.
  - `Papers.arxiv_2409_01720.theorem1_case2a_quarter_counterexample` (`Papers/arxiv_2409_01720/TheoremCounterexamples.lean`) satisfies every Case 2a hypothesis with `-p*ζ*C̃^{ball}_+ + (p/4)*(C^{ball} + p - 2) + 2*C̃^{ball} = -3/1600 < 0`, yet $\mathcal{L}V(x) \ge \frac{1}{200}\|x\|^{1/2}$ for large $\|x\|$.
- **Repairs**:
  - Correct second-order Taylor remainder proved in `taylor_integral_remainder_contDiff2` and `radialLyapunov_taylor_remainder`, yielding $\frac{p}{2}$ in `ballGeneratorPart_radialLyapunov_le` (`Papers/arxiv_2409_01720/TaylorBall.lean`) and `lemma1_generator_upper_bound` (`Papers/arxiv_2409_01720/Lemma1Estimates.lean`).
  - Sharp $\frac{p}{2}$ versions of Theorem 1 Cases 1, 2a, and 2b proved in `theorem1_case1_drift_ergodicity`, `theorem1_case2a_ball_ergodicity`, and `theorem1_case2b_ball_ergodicity` (`Papers/arxiv_2409_01720/ErgodicityTheorem.lean`). For $\zeta \le 0$ (Case 2b), since $\tilde{C}^{ball}_-, \tilde{C}^{ball} \ge 0$, the printed $\frac{p}{4}$ inequality still implies $C^{ball} + p - 2 < 0$ and therefore remains a weaker sufficient condition (`theorem1_case2b_ball_ergodicity_quarter`).

### 2. Merged $(1 + o(1))$ Error Factor in Lemma 1

- **Source location (`arXiv:2409.01720`)**: `UnbddArxiv2025.tex:353` and `:496–500` merge the two asymptotic error factors $C_1(x) \to 1$ and $C_2(x) \to 1$ into a single $(1 + o(1))(\phi^{ball}_+(x) + (p - 2)\phi^{ball}_-(x))$.
- **Formal counterexample**: `Papers.arxiv_2409_01720.lemma1_merged_o1_counterexample` (`Papers/arxiv_2409_01720/Counterexamples.lean`) exhibits a 2D two-point jump kernel with $p = 1/2$ where $\phi^{ball}_+(x) + (p - 2)\phi^{ball}_-(x) = 0$ identically for $\|x\| > 1$, $\phi^{big} = \phi^{large} = 0$, and $\mathcal{L}^{drift}V = 0$, yet $\mathcal{L}V(x) > 0$ for large $\|x\|$, violating the merged inequality for every $o(1)$ function $\eta(x) \to 0$.
- **Formalization**: Keep distinct asymptotic error factors $C_1(x)$ and $C_2(x)$ (or $(1 + \varepsilon)\phi^{ball}_+(x)$ and $(1 - \varepsilon)(p - 2)\phi^{ball}_-(x)$) in `lemma1_generator_upper_bound` and `lemma1_generator_upper_bound_asymptotic` (`Papers/arxiv_2409_01720/Lemma1Estimates.lean`).

### 3. Sign Typo in Second Denominator of $C_1(x)$

- **Source location (`arXiv:2409.01720`)**: `UnbddArxiv2025.tex:493` writes the second term of $C_1(x)$ as $\frac{2(2-p)|x|^{\lambda-1}}{(1+|x|^{\lambda-1})^{2-p}(1-|x|^{\lambda-1})^2}$.
- **Note**: Combining $|x + \theta k(x,u)|^{p-2} \le |x|^{p-2}(1 - |x|^{\lambda-1})^{p-2}$ (`UnbddArxiv2025.tex:464`) with $\frac{2|x|^{\lambda-1}}{(1-|x|^{\lambda-1})^2}$ (`UnbddArxiv2025.tex:481`) gives denominator $(1 - |x|^{\lambda-1})^{4-p}$ rather than $(1 + |x|^{\lambda-1})^{2-p}(1 - |x|^{\lambda-1})^2$, which strictly underestimates the true bound whenever $0 < r = |x|^{\lambda-1} < 1$ and $p < 2$.
- **Formal verification**: `Papers.arxiv_2409_01720.ballC1_second_denom_sign_gap` (`Papers/arxiv_2409_01720/Counterexamples.lean`).
- **Formalization**: `ballC1` (`Papers/arxiv_2409_01720/TaylorBall.lean`) uses $(1 - \|x\|^{\lambda-1})^{4-p}$ and proves `ballGeneratorPart_radialLyapunov_le` and `tendsto_ballC1_cobounded`.

### 4. Example 1: Failure of Exact $\zeta = 1$ on Positive Half-Line

- **Source location (`arXiv:2409.01720`)**: `UnbddArxiv2025.tex:588` states $\zeta = 1$ for all $\alpha \in (0, 2)$.
- **Formal counterexamples**: `Papers.arxiv_2409_01720.example1_zeta1_counterexample` (`Papers/arxiv_2409_01720/ExampleCounterexamples.lean`) and `Papers.arxiv_2409_01720.example1_driftGeneratorPart_zeta_one_fails_pos` (`Papers/arxiv_2409_01720/ExampleOne.lean`) show that for large $r > 0$ at $x = r e_0$, the positive drift $\ell(x) = r^\eta > 0$ opposes the negative jump integral so $\mathcal{L}^{drift}V(x) = -p\phi^{drift}(x) + p r^{p-1+\eta} > -p\phi^{drift}(x)$.
- **Formalization**: `example1_driftGeneratorPart_eventually_le` (`Papers/arxiv_2409_01720/ExampleOne.lean`) proves the inequality holds eventually for every $\zeta < 1$, which suffices for all three $\alpha$-regimes in `ExampleOne.lean`.

### 5. Example 1: Non-Concavity at $\alpha = 1$ and Omitted Normalizing Factors in $C$

- **Source location (`arXiv:2409.01720`)**: `UnbddArxiv2025.tex:596` proposes $f(u) = C u^{\frac{p-1+\beta}{p}} \ln u$ as a rate function on $[1, \infty)$, and `:592, 594, 596` state bounds $C \le p$ ($\alpha > 1$), $C \le \frac{p}{2} - \frac{1-\alpha}{\alpha-p}$ ($\alpha < 1$), and $C \le \frac{p}{2}(1 + \lambda)$ ($\alpha = 1$).
- **Formal counterexample**: `Papers.arxiv_2409_01720.example1_alpha1_nonconcave_counterexample` (`Papers/arxiv_2409_01720/ExampleCounterexamples.lean`) shows that for $p = 1/2, \beta = 7/8$ ($q = 3/4 > 1/2$), $f(1) = 0$ (not strictly positive on $[1, \infty)$) and $f$ fails concavity on $[1, \infty)$, so `IsValidRateFunction f` fails.
- **Repairs**:
  - `example1ShiftedLogRate C q u = C * (u + M)^q * Real.log (u + M)` with $M = \exp(1/(q(1-q)))$ is proved valid in `isValidRateFunction_example1ShiftedLogRate` (`Papers/arxiv_2409_01720/ExampleOne.lean`).
  - The sharp open rate thresholds accounting for $(\alpha-1)^{-1}$, $(1-\alpha)^{-1}$, and $\ln(u^p) = p \ln u$ are $C < p / (\alpha - 1)$ ($\alpha > 1$), $C < (\frac{p}{2} - \frac{1-\alpha}{\alpha-p}) / (1 - \alpha)$ ($\alpha < 1$), and $C < (1 + \lambda)/2$ ($\alpha = 1$). Because $\alpha - 1 < 1$, $1 - \alpha < 1$, and $p < 1$, the source paper's printed constant inequalities sit strictly inside these open thresholds and hold as corollaries (`example1_alpha_gt_one_paper_const`, `example1_alpha_lt_one_paper_const`, `example1_alpha_eq_one_paper_const`).

### 6. Example 2: Sign Typo in $\phi^{drift}$, Factor $1/2$ in Eq. `(L20)`, and Missing $p$ in $C$

- **Source locations (`arXiv:2409.01720`)**:
  - `UnbddArxiv2025.tex:609`: displays $\phi^{drift}(x) = -|x|^{p-2}|x\ell(x)| = -|x|^{p-1+\eta}$ (opposite sign, and omits the symmetric jump contribution $\int_{\mathcal{A}_x(1, |x|)} |k(x,u)| \nu(du) = 2K|x|^\beta$).
  - `UnbddArxiv2025.tex:615` (eq. `(L20)`): writes $\frac{(1-p)K^2}{2}|x|^{2\beta-1}$ instead of $(1 - p)K^2 |x|^{2\beta-1}$ (from the $\frac{p}{4}$ Taylor slip).
  - `UnbddArxiv2025.tex:617`: writes $C \le \frac{K^2}{2}(1-p)$, omitting both the factor $p$ from $-p|x|^{p-1}$ and the factor $2$.
  - (`UnbddArxiv2025.tex:603` writes $\nu\{\pm K\} = 1$ to mean $\nu = \delta_K + \delta_{-K}$, matching eq. `(605)`.)
- **Formal counterexample**: `Papers.arxiv_2409_01720.example2_phiDrift_sign_and_missing_p_counterexample` (`Papers/arxiv_2409_01720/ExampleCounterexamples.lean`) proves $\phi^{drift}(x) \ge 0$ everywhere, $\phi^{drift}(x) = 2\|x\|^{p-1+\beta}$ eventually for $p = 1/4, K = 1, \beta = 15/16, \eta = 4/5$, and `SatisfiesGeneratorLyapunov` fails at the paper's constant $C = \frac{K^2}{2}(1 - p) = \frac{3}{8}$.
- **Repairs**: `example2_growth_formulas`, `example2_driftGeneratorPart_eq`, `example2_generator_bound`, `example2_lyapunov_ball_dominant` ($0 < C < p(1-p)K^2$), `example2_lyapunov_drift_dominant`, and `example2_concrete_witness` (`Papers/arxiv_2409_01720/ExamplesTwoThree.lean`).

### 7. Example 3: Missing $\limsup$ in $C^{ball}$, Isotropic Emptiness ($d \ge 2$), and Missing Factor $2 \int \gamma^2\,d\nu$

- **Source locations (`arXiv:2409.01720`)**:
  - `UnbddArxiv2025.tex:634`: omits $\limsup_{|x|\to\infty}$ in $C^{ball}$ (well-definedness without $\limsup$ requires spherical integral invariance or an $x$-aligned kernel).
  - `UnbddArxiv2025.tex:636`: assumes $p < \min(2 - C^{ball}, 1)$ without excluding isotropic jump measures where $C^{ball} \ge 2$.
  - `UnbddArxiv2025.tex:638`: states $C \le \frac{p}{4} R^2 (2 - p - C^{ball})$, missing both the factor $2$ (giving $\frac{p}{2}$) and the spherical integral factor $I = \int_{|u|=R} \gamma_{x, U(x)u}^2 \, \nu(du)$.
- **Formal counterexamples**:
  - `Papers.arxiv_2409_01720.example3_isotropic_empty_p_counterexample` (`Papers/arxiv_2409_01720/ExampleCounterexamples.lean`) proves that for isotropic symmetric unit coordinate jumps $\sum_{i=1}^d (\delta_{e_i} + \delta_{-e_i})$ with $U(x) = I$ in dimension $d \ge 2$, $\phi^{ball}_+(x) = d \phi^{ball}_-(x)$ and $C^{ball} = d$, making $\{p > 0 : p < \min(2 - C^{ball}, 1)\}$ empty.
  - `Papers.arxiv_2409_01720.example3_missing_integral_factor_counterexample` (`Papers/arxiv_2409_01720/ExampleCounterexamples.lean`) proves on `State 1` with $R = 1, p = 1/2, \nu = \frac{1}{8}(\delta_1 + \delta_{-1})$ ($\nu(\mathbb{R}) = 1/4, \int \gamma^2\,d\nu = 1/4, C^{ball} = 1$) that `SatisfiesGeneratorLyapunov` fails at the paper's threshold $C = \frac{p}{4} R^2 (2 - p - C^{ball}) = \frac{1}{16}$.
- **Repairs**: `example3_growth_formulas`, `example3_one_le_constBall`, `example3_lyapunov_ergodicity` (with sharp threshold $0 < C < \frac{p}{2} R^2 (2 - p - C^{ball}) I_{lb}$), and the $d$-dimensional Householder witness `example3_householder_witness` (`Papers/arxiv_2409_01720/ExamplesTwoThree.lean`).

## Source & Attribution

- **Title**: *On ergodic property of the solution to a Lévy-driven SDE*
- **Author(s)**: Victoria Knopova, Yana Mokanu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.01720 (`arXiv:2409.01720v2`); arXiv math.PR (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Repaired Results

The source paper contains repairable quantitative and typographical discrepancies in its second-order Taylor remainder, Lemma 1, Theorem 1 (Cases 1 and 2a), and Examples 1–3; see [Formalization Notes](#formalization-notes) for the complete item-by-item log with line references and formal counterexamples.

- **Section 2 (Preliminaries)**: Formalizes the Section 2 definitions (`IsStronglyErgodic`, `IsPsiErgodic`, `SatisfiesLocalDobrushin`, `SatisfiesDiscreteLyapunov`, `SatisfiesGeneratorLyapunov`, `kulikPrimitive`, `kulikRateFunction`), proves that $\psi$-ergodicity implies strong ergodicity (`isStronglyErgodic_of_isPsiErgodic`), proves threshold-ball and Kulik rate convergence properties (`exists_compact_two_mul_lt_rate_of_tendsto`, `kulikRateFunction_rpow_nonneg`, `kulikRateFunction_rpow_tendsto_zero`), and proves joint satisfiability on a Markov kernel witness (`section2_ergodicity_joint_satisfiability`). As in the paper itself, the continuous-time SDE existence/Markov assumption (A1), skeleton-chain Dobrushin reduction (A2), and `[Ku18]` bridge from `SatisfiesGeneratorLyapunov` to `IsPsiErgodic` are treated as external framework context rather than derived from stochastic calculus foundations.
- **Sections 3–4 (Generator Decomposition, Lemma 1, Theorem 1)**: Constructs $C^2(\mathbb{R}^d)$ and $C^\infty(\mathbb{R}^d)$ radial Lyapunov base functions (`smoothRadialBase`, `smoothFlatRadialBase`), proves the four-part generator decomposition (`extendedGenerator_eq_four_parts`), drift identity and uniform bound (`driftGeneratorPart_radialLyapunov_eq`, `driftGeneratorPart_radialLyapunov_le_two`), exact second-order Taylor remainder (`taylor_integral_remainder_contDiff2`), small-jump/big-jump/large-jump bounds, **amended Lemma 1** with sharp $\frac{p}{2}$ coefficient and separate asymptotic factors $C_1(x), C_2(x) \to 1$ (`lemma1_generator_upper_bound`, `lemma1_generator_upper_bound_asymptotic`), and **amended Theorem 1** (`theorem1_case1_drift_ergodicity`, `theorem1_case2a_ball_ergodicity`, `theorem1_case2b_ball_ergodicity`, plus `theorem1_case2b_ball_ergodicity_quarter`).
- **Section 5 (Examples 1–3)**: Formalizes all three examples with amended thresholds and concrete witnesses (`ExampleOne.lean`, `ExamplesTwoThree.lean`), including the one-sided $\alpha$-stable regimes ($\alpha > 1$, $\alpha < 1$, and shifted log-power rate at $\alpha = 1$), the one-dimensional two-point symmetric kernel (ball-dominant and drift-dominant regimes), and the $d$-dimensional multiplicative rotated jump kernel instantiated by Householder reflections (`example3_householder_witness`).
- **Refutation Counterexamples**: Proves nine standard-Lean-axioms counterexample theorems (`Counterexamples.lean`, `TheoremCounterexamples.lean`, `ExampleCounterexamples.lean`) and `example1_driftGeneratorPart_zeta_one_fails_pos` (`ExampleOne.lean`) pinpointing each discrepancy in `UnbddArxiv2025.tex`.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2409_01720.lean` | Root entry point re-exporting all submodules |
| `Papers/arxiv_2409_01720/Defs.lean` | `State d`, `extendedGenerator`, Section 2 ergodicity/Lyapunov/Kulik definitions, Section 3 growth functions, ratio constants, lower bounds |
| `Papers/arxiv_2409_01720/GeneratorEstimates.lean` | Constructive $C^2$/$C^\infty$ radial bases, four-part generator split, drift identity & $\zeta = -2$ bound |
| `Papers/arxiv_2409_01720/TaylorBall.lean` | Second-order Taylor integral remainder, $C_1(x)$ and $C_2(x)$ asymptotics, repaired $\frac{p}{2}$ ball estimate |
| `Papers/arxiv_2409_01720/Lemma1Estimates.lean` | Intermediate big-jump and large-jump bounds, pointwise/default/asymptotic amended Lemma 1 |
| `Papers/arxiv_2409_01720/ErgodicityTheorem.lean` | Norm-like and rate-function properties, Section 2 Kulik rate & joint satisfiability, amended Theorem 1 (Cases 1, 2a, 2b) |
| `Papers/arxiv_2409_01720/Counterexamples.lean` | Counterexamples for Taylor $\frac{1}{2}$ factor, Lemma 1 $\frac{p}{4}$ & merged $(1+o(1))$, and $C_1(x)$ denominator gap |
| `Papers/arxiv_2409_01720/TheoremCounterexamples.lean` | Counterexamples refuting Theorem 1 Cases 1 and 2a under the source $\frac{p}{4}$ coefficient |
| `Papers/arxiv_2409_01720/ExampleOne.lean` | Example 1 ($\alpha \in (1, 2)$, $\alpha \in (0, 1)$, $\alpha = 1$), repaired $\zeta < 1$ drift bound, shifted log-power rate, concrete witness |
| `Papers/arxiv_2409_01720/ExamplesTwoThree.lean` | Repaired Example 2 & Example 3 bounds, concrete 1D smooth witness, $d$-dimensional Householder witness |
| `Papers/arxiv_2409_01720/ExampleCounterexamples.lean` | Counterexamples for Example 1 ($\alpha = 1$ concavity, $\zeta = 1$), Example 2 ($\phi^{drift}$ sign, missing $p$), and Example 3 (isotropic $d \ge 2$, missing $2 \int \gamma^2 d\nu$) |
| `## Formalization Notes` | Detailed formalization notes with `UnbddArxiv2025.tex` line citations, counterexamples, and repairs |
