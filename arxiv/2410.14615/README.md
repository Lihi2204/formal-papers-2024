# Asymptotically Optimal Change Detection for Unnormalized Pre- and Post-Change Distributions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference version: Arman Adibi, Sanjeev Kulkarni, H. Vincent Poor, Taposh Banerjee, and Vahid
Tarokh, *Asymptotically Optimal Change Detection for Unnormalized Pre- and Post-Change
Distributions*, `arXiv:2410.14615v2` (`main.tex`).

The following three statements in the compiled preprint do not hold literally as printed under the
paper's standing assumptions. Each entry records the exact location, a formalized counterexample on
a non-degenerate statistical model, and the corresponding sharp amended statement proved in Lean 4.

### 1. Theorem 1 (Section 5.1, `main.tex` lines 297–301; Appendix C, lines 627–666)

- **Printed statement**: Under Algorithm 1 (`main.tex` lines 225, 247), the stopping time is
  defined with threshold $\log h$:
  $$\tau = \inf\{n \ge 1 : Z(n) \ge \log h\}.$$
  Theorem 1 then asserts that for all $h > 0$, $\mathbb{E}_0[\tau] \ge e^h$.
- **Note**: Theorem 1 and Appendix C treat $h$ as the stopping threshold on $Z(n)$ rather
  than $\log h$. Under Algorithm 1's definition $\tau = \inf\{n \ge 1 : Z(n) \ge \log h\}$, the
  bound $\mathbb{E}_0[\tau] \ge e^h$ fails both at $h = 1$ (where $\log h = 0$) and for thresholds
  $h > 1$. For instance, on an i.i.d. Bernoulli model with pre-change law
  $\mathbf{P}_0(\mathrm{true}) = 1/4$ and post-change law $\mathbf{P}_1(\mathrm{true}) = 3/4$
  ($Z_0 = Z_1 = 1$, exact unbiased oracle $Y = 0$, $\gamma = 1$, satisfying
  $\mathbb{E}_0[\exp(S_n)] = 1 \le 1$), at $h = 2 > 1$ we have $\log(3) \ge \log 2$, so every
  observation $X_n = \mathrm{true}$ triggers an alarm and
  $\mathbb{E}_0[\tau_{\log 2}] \le 4 < e^2$.
- **Formalized counterexamples**:
  `Papers.arxiv_2410_14615.thm1_literal_counterexample_at_one` and
  `Papers.arxiv_2410_14615.thm1_literal_counterexample_gt_one` in
  `Papers/arxiv_2410_14615/FalseAlarm.lean`.
- **Formalization**: For any stopping threshold $b > 0$ on $Z(n)$ (i.e.
  $\tau_b = \inf\{n \ge 1 : Z(n) \ge b\}$), $\mathbb{E}_0[\tau_b] \ge e^b$
  (`arl_lower_bound_of_threshold`, `arl_lower_bound_of_indep`); equivalently, for Algorithm 1's
  threshold $b = \log h$ with $h > 1$, $\mathbb{E}_0[\tau_{\log h}] \ge h$
  (`arl_lower_bound_algorithm_one`, `arl_lower_bound_algorithm_one_of_indep`), matching the ARL
  constraint $\mathbb{E}_0[T] \ge h$ in Equation (1) (`main.tex` line 159).

### 2. Lemma 5 (Endpoint Derivative Lemma, Section 5.4.4, `main.tex` lines 448–454)

- **Printed statement**: The second identity (`main.tex` line 452) states
  $$\left.\frac{\partial \log Z_\beta}{\partial \beta}\right|_{\beta=0} = \mathbb{D}_{\mathrm{KL}}(\mathbf{P}_0, \mathbf{P}_1) + \log\left(\frac{Z_1}{Z_0}\right).$$
- **Note**: Evaluating $\mathbb{E}_{\mathbf{X} \sim \mathbf{P}_0}[\log(\tilde{\mathbf{P}}_1(\mathbf{X}) / \tilde{\mathbf{P}}_0(\mathbf{X}))]$
  yields $\mathbb{E}_{\mathbf{P}_0}[\log(\mathbf{P}_1/\mathbf{P}_0)] + \log(Z_1/Z_0) = -\mathbb{D}_{\mathrm{KL}}(\mathbf{P}_0, \mathbf{P}_1) + \log(Z_1/Z_0)$,
  with a **minus** sign on $\mathbb{D}_{\mathrm{KL}}(\mathbf{P}_0, \mathbf{P}_1)$. Whenever
  $\mathbf{P}_0 \ne \mathbf{P}_1$, $\mathbb{D}_{\mathrm{KL}}(\mathbf{P}_0, \mathbf{P}_1) > 0$, so
  the printed $+\mathbb{D}_{\mathrm{KL}}(\mathbf{P}_0, \mathbf{P}_1)$ expression strictly exceeds
  the true derivative (and contradicts convexity of $\beta \mapsto \log Z_\beta$ from Lemma 4).
- **Formalized counterexample**: `Papers.arxiv_2410_14615.lemma5_literal_counterexample` in
  `Papers/arxiv_2410_14615/ThermodynamicIntegration.lean` (Bernoulli model with
  $\tilde{\mathbf{P}}_0 = (1/4, 3/4)$ and $\tilde{\mathbf{P}}_1 = (3/4, 1/4)$).
- **Formalization**:
  $$\left.\frac{\partial \log Z_\beta}{\partial \beta}\right|_{\beta=0} = -\mathbb{D}_{\mathrm{KL}}(\mathbf{P}_0, \mathbf{P}_1) + \log\left(\frac{Z_1}{Z_0}\right)$$
  proved in `Papers.arxiv_2410_14615.deriv_log_tiPartitionFn_zero` (while the $\beta = 1$
  identity holds as printed in `deriv_log_tiPartitionFn_one`).

### 3. Lemma 6 (Section 5.4.4, `main.tex` lines 456–467; Appendix H, lines 850–869)

- **Printed statement**: Equation (25) (`main.tex` lines 461–462) asserts
  $$\mathrm{Var}[U'_\beta(\mathbf{X})] \le \mathbb{D}_{\mathrm{KL}}(\mathbf{P}_1, \mathbf{P}_0) + \mathbb{D}_{\mathrm{KL}}(\mathbf{P}_0, \mathbf{P}_1) + 2\log\left(\frac{Z_1}{Z_0}\right) + \mathbb{E}_{\beta \sim U([0,1])}\left[\left(\frac{\partial \log Z_\beta}{\partial \beta}\right)^2\right] - \log^2\left(\frac{Z_1}{Z_0}\right).$$
- **Note**: In the law of total variance, the first term is
  $\left.\frac{\partial \log Z_\beta}{\partial \beta}\right|_{\beta=1} - \left.\frac{\partial \log Z_\beta}{\partial \beta}\right|_{\beta=0} = (\mathbb{D}_{\mathrm{KL}}(\mathbf{P}_1, \mathbf{P}_0) + \log(Z_1/Z_0)) - (-\mathbb{D}_{\mathrm{KL}}(\mathbf{P}_0, \mathbf{P}_1) + \log(Z_1/Z_0)) = \mathbb{D}_{\mathrm{KL}}(\mathbf{P}_1, \mathbf{P}_0) + \mathbb{D}_{\mathrm{KL}}(\mathbf{P}_0, \mathbf{P}_1)$,
  so the $\log(Z_1/Z_0)$ terms cancel exactly. Carrying a spurious $+2\log(Z_1/Z_0)$ term makes the
  printed inequality strictly false whenever $Z_1 < Z_0$ (where $2\log(Z_1/Z_0) < 0$).
- **Formalized counterexample**: `Papers.arxiv_2410_14615.lemma6_literal_counterexample` in
  `Papers/arxiv_2410_14615/ThermodynamicIntegration.lean` (non-degenerate Bernoulli model with
  $\mathbf{P}_0 \ne \mathbf{P}_1$, $Z_0 = 1$, $Z_1 = 1/2$).
- **Formalization**: The exact law-of-total-variance identity without the $+2\log(Z_1/Z_0)$ term,
  $$\mathrm{Var}[U'_\beta(\mathbf{X})] = \mathbb{D}_{\mathrm{KL}}(\mathbf{P}_1, \mathbf{P}_0) + \mathbb{D}_{\mathrm{KL}}(\mathbf{P}_0, \mathbf{P}_1) + \mathbb{E}_{\beta \sim U([0,1])}\left[\left(\frac{\partial \log Z_\beta}{\partial \beta}\right)^2\right] - \log^2\left(\frac{Z_1}{Z_0}\right),$$
  proved in `Papers.arxiv_2410_14615.variance_tiPotentialDeriv_eq`. Note that Lemma 7
  (`integral_sq_deriv_log_tiPartitionFn_le`) and Theorem 4
  (`variance_tiPotentialDeriv_le`) hold literally as stated in the preprint once derived via the
  repaired endpoint and total-variance identities (note also that the final display of Appendix I,
  `main.tex` line 909, omits the exponent $2$ that is present in the statement of Lemma 7 on line
  473).

## Source & Attribution

- **Title**: *Asymptotically Optimal Change Detection for Unnormalized Pre- and Post-Change Distributions*
- **Author(s)**: Arman Adibi, Sanjeev Kulkarni, H. Vincent Poor, Taposh Banerjee, Vahid Tarokh
- **Copyright**: Copyright © 2024 Arman Adibi, Sanjeev Kulkarni, H. Vincent Poor, Taposh Banerjee, Vahid Tarokh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.14615 (`arXiv:2410.14615v2`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, algorithm, lemmas, and theorems of
`arXiv:2410.14615v2` in Lean 4 inside `namespace Papers.arxiv_2410_14615`, using canonical
`Mathlib` and `PaperLib` carriers (`InformationTheory.klDiv`, `MeasureTheory.Supermartingale`,
`ProbabilityTheory.cusumProcess`, `ProbabilityTheory.cusumStoppingTime`, `ProbabilityTheory.mgf`,
`ProbabilityTheory.cgf`, `ProbabilityTheory.variance`, `MeasureTheory.Measure.tilted`).

Every theoretical result in Sections 3–5 and Appendices A–I is proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms
or megatheorems. Three minor statements in `arXiv:2410.14615v2` (Theorem 1's threshold convention,
the sign at $\beta = 0$ in Lemma 5 of Section 5.4.4, and a spurious
$+2 \log(Z_1/Z_0)$ term in Lemma 6) do not hold literally as printed; for each, the
formalization includes both a concrete counterexample on a non-degenerate Bernoulli model and the
sharp amended theorem (see `## Formalization Notes`). Section 6 (synthetic MVN/EXP
simulation plots and benchmark comparisons) and Appendix Section "Experiments Details" (empirical
covariance matrices) are numerical experiments rather than mathematical theorems and are outside
the scope of formal proof.

## Module Map

| Module | Paper Section(s) | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2410_14615.Defs` | §3, §4, §5.4 | `partitionFn`, `normalizedDensity`, `normalizedMeasure`, `toReal_klDiv_normalizedMeasure`, `oracleAverage`, `lpaIncrement`, `lpaCusumStat`, `lpaCusumStoppingTime` (Algorithm 1), `wadd`, `cadd`, `condEssSup_ofReal_eq_essSup_condExp`, `cadd_le_wadd`, and TI path definitions (`tiUnnormalizedDensity`, `tiPartitionFn`, `tiMeasure`, `tiJointMeasure`) |
| `Papers.arxiv_2410_14615.FalseAlarm` | §5.1, App. A–C | Lemma 1 (`supermartingale_max_prob_le`, `supermartingale_sup'_prob_le`), Lemma 2 (`exp_oracleAverage_le`), Lemma 3 (`exists_pos_gamma_exp_unnormalizedLogRatio_add_le_one`, `exp_lpaIncrement_le_one_of_exp_oracle_le_one`, `exists_pos_gamma_exp_lpaIncrement_le_one`), amended Theorem 1 (`arl_lower_bound_of_threshold`, `arl_lower_bound_algorithm_one`), and Note 1 counterexamples (`thm1_literal_counterexample_at_one`, `thm1_literal_counterexample_gt_one`) |
| `Papers.arxiv_2410_14615.Delay` | §5.2, App. D | Appendix Lemma 8 (`integral_lpaIncrement_postChange`, `variance_oracleAverage_eq`, `variance_avg_oracle_centered_le`, `tendsto_prob_lpaPartialSum_div`) and Theorem 2 (`lpaCusum_wadd_asymptotic`, `lpaCusum_cadd_asymptotic` — both upper and lower asymptotic bounds) |
| `Papers.arxiv_2410_14615.SampleSize` | §5.3, App. E | `gammaCalibrated`, `exp_lpaIncrement_eq_mul_pow`, `hasDerivWithinAt_likRatioMgf_one`, `tendsto_cgf_div_sq_zero`, and Theorem 3 (`thm_asy_opt_exp_le_one`, `thm_asy_opt_cadd_asymptotic`, `thm_asy_opt_wadd_asymptotic`, `thm_asy_opt`) |
| `Papers.arxiv_2410_14615.ThermodynamicIntegration` | §5.4, App. F–I | TI identities (§5.4.2, `deriv_log_tiPartitionFn_eq_expectation`, `tiJointMeasure_expectation_eq_log_ratio`), importance-sampling identities (§5.4.3), Lemma 4 (`iteratedDeriv_two_log_tiPartitionFn_eq_variance`, `monotoneOn_deriv_log_tiPartitionFn`), repaired Lemma 5 (`deriv_log_tiPartitionFn_one`, `deriv_log_tiPartitionFn_zero`) + Note 2 counterexample (`lemma5_literal_counterexample`), amended Lemma 6 (`variance_tiPotentialDeriv_eq`) + Note 3 counterexample (`lemma6_literal_counterexample`), Lemma 7 (`integral_sq_deriv_log_tiPartitionFn_le`), Theorem 4 (`variance_tiPotentialDeriv_le`), and joint non-vacuity witness (`exists_nontrivial_ti_model`) |

## Verification

Build and inspect the entire formalization via:

```bash
lake build
lake exe axioms --module Papers.arxiv_2410_14615
```
