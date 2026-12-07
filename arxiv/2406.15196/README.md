# Relative Aging Comparisons of Record Values (`arXiv:2406.15196`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers and references below refer to the compiled LaTeX source `a20243.tex` of Mohamed Kayid, *"Stochastic comparisons of record values based on their relative aging"* (`arXiv:2406.15196`).

### 1. Example 4.2 (`a20243.tex` lines 578 and 580)

For inverse Weibull distributions $F_X(t) = \exp(-4/t^4)$ and $F_Y(t) = \exp(-2/t^4)$ ($t > 0$) with $m = 3$ and $n = 2$, the base reversed hazard rates are $r_X(t) = 16/t^5$ and $r_Y(t) = 8/t^5$. Substituting $w = -\ln F_X(t) = 4/t^4$ into $\xi_3(u) = 1 + 2/w + 2/w^2$ and $w = -\ln F_Y(t) = 2/t^4$ into $\xi_2(u) = 1 + 1/w$ yields:
$$r_{X_{L_3}}(t) = \frac{256}{t^5(16 + 8t^4 + 2t^8)}, \qquad r_{Y_{L_2}}(t) = \frac{16}{t^5(t^4 + 2)}.$$

- **Line 578** prints $t^4$ in place of $t^5$ in the denominator of $r_{X_{L_3}}(t)$, giving $\frac{256}{t^4(16 + 8t^4 + 2t^8)}$.
  - **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_15196.errata_exa7777_rX_L3_ne_printed` evaluates both sides at $t = 2$, showing that the printed expression equals $1/41$ while $r_{X_{L_3}}(2) = 1/82$.
- **Line 580** prints $r_{Y_{L_2}}(t) = \frac{16(t^4 + 2}{16 + 8t^4 + 2t^8}$ (with a missing closing parenthesis and swapped numerator/denominator factors).
  - **Lean 4 counterexample and formalization**: `Papers.arxiv_2406_15196.errata_exa7777_rY_L2_ne_printed` evaluates both sides at $t = 1$, showing that the printed expression equals $24/13$ while $r_{Y_{L_2}}(1) = 16/3$.
- **Amended expressions**: Proved for all $t > 0$ in `Papers.arxiv_2406_15196.exa7777`.
- *(Minor typographical note)*: In the proof of Theorem 4.2 (line 552), an intermediate equation prints $\sup_{0 < u < 1} \frac{\psi_n(u)}{\psi_m(u^{c_1})}$ before the final display recovers the intended supremum $\sup_{0 < u < 1} \frac{\psi_n(u^{1/c_0^*})}{\psi_m(u)} \le c_1^*$ from the theorem statement.

### 2. Section 5 (`a20243.tex` lines 604 and 608) — Finite-$\delta$ vs. Infinitesimal Conditional Ratios

#### 2a. Upper-record conditional failure-probability ratio (line 604)

Line 604 states the implication
$$X_{U_m} \preceq_c Y_{U_n} \;\Longrightarrow\; \frac{P(X_{U_m} \le t_1 + \delta \mid X_{U_m} > t_1)}{P(Y_{U_n} \le t_1 + \delta \mid Y_{U_n} > t_1)} \le \frac{P(X_{U_m} \le t_2 + \delta \mid X_{U_m} > t_2)}{P(Y_{U_n} \le t_2 + \delta \mid Y_{U_n} > t_2)}, \qquad t_1 \le t_2 \in \mathbb{R}^+,$$
for small positive $\delta$. For any fixed finite $\delta > 0$, this implication does not hold in general, even when $m = n = 1$ and the hazard-rate ratio $h_X(t)/h_Y(t)$ is constant:

- **Counterexample**: Take Lomax (Pareto Type II) distributions $\bar{F}_X(t) = (1+t)^{-1}$ and $\bar{F}_Y(t) = (1+t)^{-2}$ ($t \ge 0$) with $m = n = 1$. Here $h_X(t)/h_Y(t) = 1/2$ is constant, so $X_{U_1} \preceq_c Y_{U_1}$ holds, while for every $\delta > 0$ the conditional ratio equals $\frac{1 + t + \delta}{2(1 + t) + \delta}$, which is strictly decreasing for all $0 \le t_1 < t_2$ (in particular dropping from $\frac{2+\delta}{4+\delta}$ at $t_1 = 1$ to $\frac{3+\delta}{6+\delta}$ at $t_2 = 2$, and from $3/5$ to $4/7$ at $\delta = 1$). Formalized for all $\delta > 0$ and $0 \le t_1 < t_2$ in `Papers.arxiv_2406_15196.errata_line604_counterexample`.
- **Infinitesimal repair**: Rescaling by $\delta$ and passing to $\delta \to 0^+$ recovers the hazard-rate ratio $h_{X_{U_m}}(t)/h_{Y_{U_n}}(t)$, which is nondecreasing in $t$ under $X_{U_m} \preceq_c Y_{U_n}$. Formalized in `Papers.arxiv_2406_15196.errata_line604_infinitesimal_repair` and `Papers.arxiv_2406_15196.errata_line604_infinitesimal_repair_monotone`.

#### 2b. Lower-record conditional past-probability ratio (line 608)

Line 608 states the dual implication
$$X_{L_m} \preceq_b Y_{L_n} \;\Longrightarrow\; \frac{P(X_{L_m} > t_1 - \delta \mid X_{L_m} \le t_1)}{P(Y_{L_n} > t_1 - \delta \mid Y_{L_n} \le t_1)} \ge \frac{P(X_{L_m} > t_2 - \delta \mid X_{L_m} \le t_2)}{P(Y_{L_n} > t_2 - \delta \mid Y_{L_n} \le t_2)}, \qquad t_1 \le t_2 \in \mathbb{R}^+,$$
for small positive $\delta$. For fixed finite $\delta > 0$, this implication likewise fails in general:

- **Counterexample**: Take inverse exponential distributions $F_X(t) = \exp(-2/t)$ and $F_Y(t) = \exp(-1/t)$ ($t > 0$) with $m = n = 1$. Here $r_X(t)/r_Y(t) = 2$ is constant, so $X_{L_1} \preceq_b Y_{L_1}$ holds, while for every $\delta > 0$ and all $t > \delta$ the conditional ratio equals $1 + \exp(-\delta / (t(t - \delta)))$, which is strictly increasing for all $\delta < t_1 < t_2$ (in particular, at $t_1 = 1 < t_2 = 2$ for every $0 < \delta < 1$, and at $t_1 = 2\delta < t_2 = 3\delta$ for every $\delta > 0$). Formalized for all $0 < \delta < t_1 < t_2$ in `Papers.arxiv_2406_15196.errata_line608_counterexample`.
- **Infinitesimal repair**: Passing to the $\delta \to 0^+$ limit recovers the reversed hazard-rate ratio $r_{X_{L_m}}(t)/r_{Y_{L_n}}(t)$, which is nonincreasing in $t$ under $X_{L_m} \preceq_b Y_{L_n}$. Formalized in `Papers.arxiv_2406_15196.errata_line608_infinitesimal_repair`.

## Source & Attribution

- **Title**: *Stochastic comparisons of record values based on their relative aging*
- **Author(s)**: Mohamed Kayid
- **Copyright**: Copyright © 2024 Mohamed Kayid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15196 (`arXiv:2406.15196v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Mohamed Kayid's preprint *"Stochastic comparisons of record values based on their relative aging"* (`arXiv:2406.15196`, compiled from `a20243.tex`). All definitions, theorems, remarks, and numerical examples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no open-conjecture assumptions.

All paper-specific declarations live inside `namespace Papers.arxiv_2406_15196` and reuse canonical probability, survival-analysis, total-positivity, and record-distribution theory from `Mathlib`, `TauCeti`, and `PaperLib`:
- Total positivity of order 2 (`TP_2`), reverse regularity of order 2 (`RR_2`), Karlin's composition theorem, and Misra–van der Meulen's discrete monotone expectation lemma (`PaperLib.Analysis.Convex.TotalPositivity`).
- Reversed hazard rates, DRHR aging, and reversed hazard rate order (`PaperLib.Statistics.Survival.ReversedHazard`); hazard rates, IFR/DFR aging, relative aging orders (`RelHazardRateLe`, `RelReversedHazardRateLe`), and cumulative hazard / reversed-hazard ratio bridges (`PaperLib.Statistics.Survival.RelativeAging`).
- Exact 1-based upper and lower record distributions, survival/CDF series expansions, Lebesgue densities, and the exponential-to-Erlang/Gamma record law (`PaperLib.Statistics.Survival.RecordDistributions`).

Routine analytical regularity assumptions left implicit in the preprint (such as continuous marginal CDFs, positivity of survival/CDF/hazard functions on the active domain, differentiability of densities/CDFs where log-derivatives are taken, and existence of finite positive endpoint limits $c_0, c_1, c_0^*, c_1^*$) are stated explicitly as theorem hypotheses. Two verified mathematical discrepancies in `a20243.tex`—printed closed-form denominators in Example 4.2 and finite-$\delta$ versus infinitesimal conditional-ratio implications in Section 5—are formalized with compiling counterexamples and amended statements documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Reference | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2 (Definitions 2.1–2.4) | Relative aging orders ($\preceq_c, \preceq_b$), classical orders ($\preceq_{hr}, \preceq_{rh}, \preceq_{st}$), aging classes ($\mathrm{IFR}, \mathrm{DRHR}$) | `Preliminaries.lean` | `relHazardRateOrder`, `relReversedHazardRateOrder`, `hazardRateOrder`, `reversedHazardRateOrder`, `stochOrder`, `isIFR`, `isDRHR` |
| Section 2 (Equations (1)–(4)) | 1-based upper and lower record laws, PDFs, survival/CDF series, i.i.d. invariance | `Preliminaries.lean` | `upperRecordLaw`, `lowerRecordLaw`, `upperRecordPDF`, `lowerRecordPDF`, `survivalFun_upperRecordLaw`, `cdf_lowerRecordLaw` |
| Section 3 (Equations (6)–(7)) | Upper-record hazard rate identity $h_{X_{U_m}}(t) = h_X(t) / \xi_m(\bar{F}_X(t))$ | `UpperRecords.lean` | `hazardRate_upperRecordLaw` |
| Section 3 (Theorem 3.1) | Preservation of $\preceq_c$ under $X \succeq_{st} Y$ and $m \ge n$ | `UpperRecords.lean` | `relHazardRateOrder_upperRecord_same`, `relHazardRateOrder_upperRecord_same_index`, `thm1` |
| Section 3 (Example 3.1) | Exponential / Erlang upper-record and partial-sum convolution comparison | `UpperRecords.lean` | `upperRecordLaw_expMeasure_eq_gammaMeasure`, `map_sum_expMeasure_eq_upperRecordLaw`, `hazardRate_sum_expMeasure`, `example1`, `example1_gammaMeasure`, `example1_sum_expMeasure` |
| Section 3 (Lemma 3.1) | Monotonicity of $\psi_n(u) = u \xi_n'(u)/\xi_n(u)$ | `Preliminaries.lean` | `xi`, `xiDeriv`, `hasDerivAt_xi`, `psi`, `monotoneOn_psi` |
| Section 3 (Theorem 3.2, Remark 3.1) | Relaxed preservation without $X \succeq_{st} Y$; equal-distribution case | `Preliminaries.lean`, `UpperRecords.lean` | `monotoneOn_xi_div`, `sup_psi_div_le_one_of_le`, `thm2`, `rem1` |
| Section 3 (Example 3.2) | Lomax distributions with $X \preceq_{st} Y$ (hence $X \nsucceq_{st} Y$) yet $X_{U_3} \preceq_c Y_{U_2}$ | `UpperRecords.lean` | `lomaxXMeasure`, `lomaxYMeasure`, `not_stochOrder_lomaxY_lomaxX`, `exa7` |
| Section 4 (Equations (9)–(10)) | Lower-record reversed hazard rate identity $r_{X_{L_m}}(t) = r_X(t) / \xi_m(F_X(t))$ | `LowerRecords.lean` | `reversedHazardRate_lowerRecordLaw` |
| Section 4 (Theorem 4.1, Example 4.1) | Preservation of $\preceq_b$ under $X \preceq_{st} Y$ and $m \ge n$; shape-2 inverse Weibull example | `LowerRecords.lean` | `relReversedHazardRateOrder_lowerRecord_same`, `thm3`, `invPowExpMeasure`, `exa777` |
| Section 4 (Theorem 4.2, Example 4.2) | Relaxed preservation of $\preceq_b$; common-distribution remark; shape-4 inverse Weibull example (with corrected formulas) | `LowerRecords.lean` | `thm4`, `eq_distrib_lowerRecords`, `exa7777`, `errata_exa7777_rX_L3_ne_printed`, `errata_exa7777_rY_L2_ne_printed` |
| Section 5 | IFR/DRHR inheritance for records and finite-$\delta$ vs infinitesimal conditional probability ratios | `UpperRecords.lean`, `LowerRecords.lean` | `isIFR_upperRecordLaw_of_relHazardRateOrder`, `isDRHR_lowerRecordLaw_of_relReversedHazardRateOrder`, `errata_line604_counterexample`, `errata_line604_infinitesimal_repair`, `errata_line608_counterexample`, `errata_line608_infinitesimal_repair` |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2406_15196
lake exe axioms --module Papers.arxiv_2406_15196
```
