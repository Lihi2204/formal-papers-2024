# Weighted Cumulative Residual Entropy Generating Function and Its Properties (`arXiv:2402.06571`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Weighted cumulative residual Entropy Generating Function and its properties* by Smitha S., Sudheesh K. Kattumannil, and Sreedevi E. P (`arXiv:2402.06571`).

## Formalization Notes

The following discrepancies in `main.tex` (`arXiv:2402.06571`) were identified during formalization, repaired in the main Lean theorems, and accompanied by compiling counterexamples in [`Errata.lean`](Papers/arxiv_2402_06571/Errata.lean).

1. **Section 2, Example 1 (`main.tex`, lines 124–136)**:
   - *Source statement*: For $X \sim \mathrm{Uniform}(0, 2)$ and $Y \sim \mathrm{Uniform}(2, 4)$, the preprint states $C_s(X) = \frac{2}{s+1}$ and $C_s(Y) = \frac{2}{s+1}$ (concluding $C_s(F) = C_s(G)$), and writes $C_s(W, F) = \frac{4}{(s+1)(s+2)}$ alongside $C_s(W, F) = \frac{4(s+3)}{(s+1)(s+2)}$.
   - *Discrepancy & repair*: Because $Y$ is supported on $[2, 4]$, its survival function satisfies $\bar{F}_Y(x) = 1$ for all $x \in [0, 2]$. Integrating over $(0, \infty)$ therefore includes $\int_0^2 1^s\,dx = 2$ in $C_s(Y)$ and $\int_0^2 x \cdot 1^s\,dx = 2$ in $C_s(W, G)$. Thus $C_s(Y) = 2 + \frac{2}{s+1} \ne \frac{2}{s+1} = C_s(X)$ and $C_s(W, G) = 2 + \frac{4(s+3)}{(s+1)(s+2)}$ (with $C_s(W, F)$ in the second display a label misprint for $C_s(W, G)$). The strict ordering $C_s(W, F) < C_s(W, G)$ for all $s > 0$ still holds (`wcregf_uniformMeasure_zero_two_lt_two_four`; counterexamples `counterexample_example1_cregf_ne`, `counterexample_example1_wcregf`).

2. **Section 2, Table 1 (Uniform and Pareto rows, `main.tex`, lines 146 and 150) and Affine Transformation (`main.tex`, line 161)**:
   - *Source statement*: Table 1 lists $C_s(W, F) = \frac{(b-a)(as + a + b)}{(s+1)(s+2)}$ for $\mathrm{Uniform}(a, b)$ and $C_s(W, F) = \frac{1}{\lambda s - 2}$ ($\lambda s > 2$) for Pareto survival $\bar{F}(x) = x^{-\lambda}$ ($x \ge 1$). For $Y = aX + b$ ($a > 0$, $b \ge 0$), line 161 states $C_s(W, Y) = a^2 C_s(W, F) + ab\,C_s(X)$.
   - *Discrepancy & repair*: Integrating from $0$ rather than from the left support endpoint contributes $\int_0^a x\,dx = a^2 / 2$ for $\mathrm{Uniform}(a, b)$ ($0 \le a < b$), $\int_0^1 x\,dx = 1 / 2$ for Pareto on $[1, \infty)$, and $\int_0^b y\,dy = b^2 / 2$ for $Y = aX + b$ when $X \ge 0$. The exact formulas are $\frac{a^2}{2} + \frac{(b-a)(as + a + b)}{(s+1)(s+2)}$, $\frac{1}{2} + \frac{1}{\lambda s - 2}$, and $a^2 C_s(W, F) + ab\,C_s(X) + \frac{b^2}{2}$ (`wcregf_uniformMeasure`, `wcregf_paretoMeasure`, `wcregf_map_affine`; counterexamples `counterexample_table1_uniform`, `counterexample_table1_pareto`, `counterexample_affine_shift`).

3. **Section 3, Table 2 (Lomax row, `main.tex`, line 206)**:
   - *Source statement*: For Lomax survival $\bar{F}(x) = \left(\frac{m}{m+x}\right)^n$ ($m, n > 0$, $ns > 2$, $t \ge 0$), Table 2 prints $C_s(W, F, t) = \frac{m+t}{ns - 2}\bigl[t + \frac{m+t}{ns - 2}\bigr]$.
   - *Discrepancy & repair*: Integrating $x(m/(m+x))^{ns}$ on $(t, \infty)$ via $x = (m + t) + (x - t)$ gives $\frac{m+t}{ns - 1}\bigl[t + \frac{m+t}{ns - 2}\bigr]$: the outer denominator is $ns - 1$ rather than $ns - 2$, reducing at $t = 0$ to $\frac{m^2}{(ns - 1)(ns - 2)}$ in Table 1 (`dwcregf_lomaxMeasure`; counterexample `counterexample_table2_lomax`).

4. **Section 3, Theorem 2 (`main.tex`, lines 219–221)**:
   - *Source statement*: Theorem 2 states $C_s(W, F) < m_F(W; 0)$ for all $s > 0$.
   - *Discrepancy & repair*: Since $m_F(W; 0) = C_1(W, F)$, equality $C_1(W, F) = m_F(W; 0)$ holds at $s = 1$, strict inequality $C_s(W, F) < m_F(W; 0)$ holds for $s > 1$ (`wcregf_lt_weightedMRL_zero`), and the strict inequality reverses to $m_F(W; 0) < C_s(W, F)$ for $0 < s < 1$ (`weightedMRL_zero_lt_wcregf`; counterexamples `counterexample_theorem2_eq_at_one`, `counterexample_theorem2_reverse_lt`).

5. **Section 3, Theorem 3 (`main.tex`, lines 224–226)**:
   - *Source statement*: Theorem 3 states $C_s(W, X; t) \le m_F(W; t)$ for all $s > 0$.
   - *Discrepancy & repair*: Because $0 \le \bar{F}(x)/\bar{F}(t) \le 1$ for $x \ge t$, raising to power $s$ reverses direction across $s = 1$: $C_s(W, X; t) \le m_F(W; t)$ holds for $s \ge 1$ (`dwcregf_le_weightedMRL`), whereas $m_F(W; t) \le C_s(W, X; t)$ holds for $0 < s \le 1$ (`weightedMRL_le_dwcregf`; counterexample `counterexample_theorem3_reverse_lt`).

6. **Section 3, Theorem 6 (`main.tex`, lines 281–287)**:
   - *Source statement*: Theorem 6 states that $s C_s(W, X; t) = m_F(W; t)$ holds if and only if $X$ has a Rayleigh distribution, without excluding $s = 1$.
   - *Discrepancy & repair*: At $s = 1$, $1 \cdot C_1(W, X; t) = m_F(W; t)$ holds identically for every distribution (`dwcregf_one_eq_weightedMRL`). The Rayleigh characterization holds for all $s > 0$ with $s \ne 1$ (`mul_dwcregf_eq_weightedMRL_iff_rayleighMeasure`; counterexample `counterexample_theorem6_non_rayleigh_at_one`).

7. **Minor typographical and sign notes (`main.tex`, lines 111, 347, 381–383, 394)**:
   - Line 111 omits the minus sign on $C_s'(W, F)|_{s=1}$ described in line 109 (`deriv_wcregf_one_eq_neg_weightedCRE`).
   - Line 347 writes $C_{m,n}$ and $h$ in the display for $\widehat{\Delta}$ as misprints for $\binom{n}{s+1}$ and $h_1$ (`rayleighTestStat`).
   - Lines 381–383 omit the overall $1/2$ factor and subtracted mean $\Delta(F)$ in the intermediate conditional expectation display in the proof of Theorem 7, write $X_1, \ldots, X_s$ for $X_1, \ldots, X_{s+1}$, and print $+sk/(2(s+1))$ instead of $-sk/(2(s+1))$; the $(1/2)^2 = 1/4$ variance factor in Theorem 7 is unaffected (`uStatProj1_rayleighTestKernel_eq`, `variance_uStatProj1_rayleighTestKernel`).
   - Line 394 (Corollary 1) writes the limiting null variance of $\sqrt{n}\widehat{\Delta}$ as $\sigma_0^2$ rather than $(s + 1)^2 \sigma_0^2$ from Theorem 7 (`tendstoInDistribution_rayleighTestStat_rayleighMeasure`).

## Source & Attribution

- **Title**: *Weighted cumulative residual Entropy Generating Function and its properties*
- **Author(s)**: Smitha S., Sudheesh K. Kattumannil, Sreedevi E. P
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2402.06571 (`arXiv:2402.06571v1`); arXiv math.ST (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, corollaries, closed-form distribution evaluations, and counterexamples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`, `TauCeti`, and `PaperLib` carriers.

- **Covered mathematical results**:
  - Definitions of the cumulative residual entropy generating function $C_s(F)$ (`cregf`), weighted cumulative residual entropy generating function $C_s(W, F)$ (`wcregf`), weighted cumulative residual entropy (`weightedCRE`), dynamic WCREGF $C_s(W, X; t)$ (`dwcregf`), weighted mean residual lifetime $m_F(W; t)$ (`weightedMRL`), and Rayleigh departure functional $\Delta(F)$ (`deltaDeparture`).
  - Differentiation of $C_s(W, F)$ at $s = 1$ recovering weighted cumulative residual entropy, and the layer-cake second-moment identity $m_F(W; 0) = \frac{1}{2}\mathbb{E}[X^2]$.
  - Example 1, Table 1, and Table 2 closed-form formulas for Uniform, Exponential, Pareto, Lomax, and Rayleigh distributions, together with affine transformation, proportional hazards, and series-system identities.
  - Theorem 1 (Shannon differential entropy lower bound $C_s(W, F) \ge \exp(H(X) + \mathbb{E}[\log X] - s)$).
  - Theorems 2–6 (stochastic comparisons with weighted mean residual lifetime, hazard-rate relation, density-free survival reconstruction and distribution uniqueness via DWCREGF, and characterizations of the Rayleigh distribution).
  - Section 4 departure-measure identities (density integral representation and expected squared-minimum formula for $\Delta(F)$), null vanishing under $H_0$, strict positivity under decreasing DWCREGF alternatives $H_1$ (with concrete witness `Weibull(4, 1)`), U-statistic central limit theorem (Theorem 7), null-hypothesis convergence in distribution (Corollary 1), and exact $s = 1$ null variance evaluation $\theta^4 / 12$.
- **Numerical illustrations outside scope**: Section 5 Monte Carlo empirical power tables (R simulations) and Section 6 parametric bootstrap $p$-values on empirical datasets are computational illustrations rather than mathematical theorems.
- **Statement discrepancies**: Adjusted formulations and compiling counterexamples for boundary-interval and parameter-restriction discrepancies in the source preprint are documented in `## Formalization Notes` and formalized in [`Papers/arxiv-2402.06571/Errata.lean`](Papers/arxiv_2402_06571/Errata.lean).

## Module Map

- [`Papers/arxiv-2402.06571.lean`](Papers/arxiv_2402_06571/) — root umbrella importing all modules below.
- [`Papers/arxiv-2402.06571/Defs.lean`](Papers/arxiv_2402_06571/Defs.lean) — core generating functionals (`cregf`, `wcregf`, `weightedCRE`, `dwcregf`, `weightedMRL`, `deltaDeparture`), derivative at $s = 1$, second-moment identity, and canonical `rayleighMeasure` and `lomaxMeasure` definitions.
- [`Papers/arxiv-2402.06571/Properties.lean`](Papers/arxiv_2402_06571/Properties.lean) — Example 1, Table 1 and Table 2 closed forms, affine/proportional-hazards/series-system properties, and Theorem 1.
- [`Papers/arxiv-2402.06571/Characterizations.lean`](Papers/arxiv_2402_06571/Characterizations.lean) — Theorems 2–6: ordering comparisons with WMRL, hazard-rate differential relation, survival reconstruction and uniqueness, and Rayleigh characterizations.
- [`Papers/arxiv-2402.06571/DepartureMeasure.lean`](Papers/arxiv_2402_06571/DepartureMeasure.lean) — minimum-squared expectation and density integral representations of `deltaDeparture`, null vanishing, strict positivity under antitone DWCREGF alternatives, and the `Weibull(4, 1)` witness.
- [`Papers/arxiv-2402.06571/RayleighTest.lean`](Papers/arxiv_2402_06571/RayleighTest.lean) — symmetric U-statistic kernel `rayleighTestKernel`, empirical test statistic `rayleighTestStat`, first-order score `rayleighTestScore`, Hájek projection identity, and Theorem 7 asymptotic normality.
- [`Papers/arxiv-2402.06571/RayleighNullVariance.lean`](Papers/arxiv_2402_06571/RayleighNullVariance.lean) — Corollary 1 null-hypothesis convergence in distribution and exact $s = 1$ null variance evaluation $\theta^4 / 12$.
- [`Papers/arxiv-2402.06571/Errata.lean`](Papers/arxiv_2402_06571/Errata.lean) — compiling counterexamples on genuine probability measures for the discrepancies recorded in `## Formalization Notes`.
