# On Exponential Convergence of Random Variables (`arXiv:2406.03644`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dawid Tarłowski, *On Exponential Convergence of Random Variables*,
`arXiv:2406.03644` (submitted 2024-06-05; *Applicationes Mathematicae* 51 (2024), 1–11),
formalized inside `namespace Papers.arxiv_2406_03644` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero unproven
conjectures.

## Formalization Notes

Source inspected: `Exponential.Tar.tex` (`arXiv:2406.03644`,
submitted 2024-06-05; Dawid Tarłowski, *On Exponential Convergence of Random Variables*,
*Applicationes Mathematicae* 51 (2024), 1–11).

### 1. Subsection 3.1 (`Exponential.Tar.tex`, line 352): Limit-index typo `\limsup_{t\to\infty}` for `\limsup_{\varepsilon\to 0^+}`

- **Compiled source text** (`Exponential.Tar.tex`, lines 350–354):
  > In particular, if the following constant
  > $$A=\overline{R}(E[f(X_t)-f_{\min}],t\in\mathbb{N})=\limsup_{t\to\infty}\sqrt[t]{E[f(X_t)-f_{\min}]}$$
  > satisfies $A<1$ then by Theorem 4 (`\ref{T2}`) we have the following upper bound
  > $\limsup_{t\to\infty}\frac{E[\tau_\varepsilon]}{|\log(\varepsilon)|}\leq\frac{-1}{\log(A)}$
  > and the following control of the asymptotic behaviour of $E[\tau_\varepsilon]$ with
  > $\varepsilon\to0^+$: $E[\tau_\varepsilon]\leq C(\varepsilon)\cdot |\log(\varepsilon)|$, where
  > $C\colon (0,1)\to\mathbb{R}^+$ satisfies $\limsup_{\varepsilon\to0^+}C(\varepsilon)\leq\hat{A}=\frac{-1}{\log(A)}$.

- **Note**: Because $\tau_\varepsilon = \inf\{t \in \mathbb{N} \colon f(X_t) < f_{\min} + \varepsilon\}$
  already infimizes over $t \in \mathbb{N}$, the quotient $E[\tau_\varepsilon] / |\log(\varepsilon)|$
  does not depend on $t$. Writing `\limsup_{t\to\infty}` (via the macro `\Cr` defined as
  `\limsup\limits_{t\to\infty}` on line 108) makes the left-hand side equal to the fixed-$\varepsilon$
  ratio $E[\tau_\varepsilon] / |\log(\varepsilon)|$, which need not be bounded by $-1/\log(A)$ for any
  fixed $\varepsilon \in (0, 1)$ when $X_t$ carries an initial multiplicative offset $> 1$. Both
  Theorem 4 (`\label{T2}`, line 302) that is cited immediately before the display and the sentence
  immediately following it (`with \varepsilon \to 0^+`) show that the intended limit is
  `\limsup_{\varepsilon\to 0^+}`.

- **Lean formalization and counterexample**:
  - Amended statement (`\varepsilon \to 0^+`):
    `Papers.arxiv_2406_03644.limsup_lintegral_hittingAfter_sublevel_div_abs_log_le` (and its
    explicit factor form `Papers.arxiv_2406_03644.exists_factor_lintegral_hittingAfter_sublevel_le`
    in `Papers/arxiv_2406_03644/Applications.lean`).
  - Fixed-$\varepsilon$ counterexample to the literal `t \to \infty` reading across all
    $\varepsilon \in (0, 1)$:
    `Papers.arxiv_2406_03644.counterexample_fixed_eps_sublevel_hitting_bound` in
    `Papers/arxiv_2406_03644/Applications.lean` constructs a fair two-state probability space on
    `Bool`, Borel-measurable nonnegative objective $f(x) = |x|$ on $K = \mathbb{R}$ attaining its
    global minimum $f_{\min} = 0$ (`IsLeast (Set.range f) f_min`), and a measurable process
    $X_t(\mathrm{true}) = 4 \cdot 2^{-t}$, $X_t(\mathrm{false}) = 8 \cdot 2^{-t}$ satisfying
    $E[f(X_t) - f_{\min}] = 6 \cdot 2^{-t}$ and $A = 1/2 < 1$, while for **every** fixed
    $\varepsilon \in (0, 1)$ we have $\tau_\varepsilon \ge \frac{-\log \varepsilon}{\log 2} + 1$
    and hence
    $$\limsup_{t \to \infty} \frac{E[\tau_\varepsilon]}{|\log(\varepsilon)|} = \frac{E[\tau_\varepsilon]}{-\log \varepsilon} \ge \frac{1}{\log 2} + \frac{1}{-\log \varepsilon} > \frac{1}{\log 2} = \frac{-1}{\log A}.$$

## Source & Attribution

- **Title**: *On Exponential Convergence of Random Variables*
- **Author(s)**: Dawid Tarłowski
- **Copyright**: Copyright © 2024 Dawid Tarłowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03644 (`arXiv:2406.03644v3`); DOI: https://doi.org/10.4064/am2540-7-2024; Applicationes Mathematicae 51 (2024), 1-11 (Rank #156)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, observation, lemma, theorem, conclusion, example, and subsection
application in `Exponential.Tar.tex` (`arXiv:2406.03644`) is
formalized under standard Lean axioms on Mathlib and TauCeti probability/measure-theory carriers
(`MeasureTheory.Measure`, `MeasureTheory.IsProbabilityMeasure`, `MeasureTheory.hittingAfter`,
`ENNReal.log`, `EReal.exp`, and `MeasureTheory.essSup`). One minor typographical limit-index slip
in Subsection 3.1 (`\limsup_{t\to\infty}` in place of `\limsup_{\varepsilon\to 0^+}` at line 352)
is documented with a counterexample in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2406_03644.lean`: root export module.
- `Papers/arxiv_2406_03644/ConvergenceRate.lean`: deterministic exponential convergence rate
  `expConvRate`, six-way characterization (`expConvRate_le_tfae`), deterministic hitting-time
  logarithmic asymptotics, trajectory-vs-expectation exponential rate bounds, tail-probability
  convergence rate bounds, and essential-supremum lower bounds.
- `Papers/arxiv_2406_03644/HittingTimes.lean`: discrete `hittingAfter` measurability and
  layer-cake tail-sum expectation identity, almost-sure envelopes and hitting-time bounds from
  `essSup`, heavy-tailed indicator process (`tailIndicatorProcess`), trajectory tail-envelope
  stopping time (`tailEnvelopeTime`), and integrability plus logarithmic growth rate bounds for
  expected hitting times.
- `Papers/arxiv_2406_03644/Applications.lean`: applications to stochastic optimization
  (`IsLeast (Set.range f) f_min` sublevel hitting times), long-run risk-sensitive wealth control
  (`riskSensitiveCriterion` for $\gamma < 0$ and its $\gamma \to 0^-$ limit), and parameter
  estimation (mean squared error on $\mathbb{R}$ and mean distance on metric spaces), together
  with a non-degenerate joint witness and the Subsection 3.1 fixed-$\varepsilon$ counterexample.

## Source-to-Lean Correspondence

| Source item (`Exponential.Tar.tex`) | Lean declaration(s) in `Papers.arxiv_2406_03644` |
|:--- |:--- |
| Eq. (1), Def. 1, Eq. (7) | `expConvRate`, `expConvRate_def`, `measurable_expConvRate`, `measurable_expConvRate_ofReal` |
| Sec. 2 prose around rate `1` (line 210) | `expConvRate_le_one_of_tendsto_zero`, `expConvRate_const_one`, `expConvRate_inv_nat_add_one`, `tendsto_zero_of_expConvRate_lt_one`, `exists_subseq_ge_pow_of_one_lt_expConvRate` |
| Observation 1 (`\label{O1}`, items 1–6 & Eq. (5)) | `expConvRate_le_tfae`, `expConvRate_ofReal_le_iff_limsup_log_le`, `expConvRate_ofReal_le_iff_forall_bddAbove`, `expConvRate_ofReal_le_iff_forall_tendsto_zero`, `expConvRate_ofReal_le_iff_forall_summable`, `expConvRate_ofReal_le_iff_forall_tsum_tail_lt_top`, `limsup_hittingAfter_div_abs_log_le` |
| Eq. (6) | `expConvRate_eq_sInf`, `bddAbove_and_le_sSup_mul_pow_of_expConvRate_lt` |
| Eq. (2), Theorem 2 | `ae_expConvRate_ennreal_le_lintegral`, `prob_expConvRate_ennreal_le_lintegral`, `ae_expConvRate_le_lintegral`, `prob_expConvRate_le_lintegral` |
| Eq. (4) | `expConvRate_meas_ge_le_lintegral`, `exists_tendsto_expConvRate_meas_ge_le` |
| Conclusion 3 | `essSup_expConvRate_ennreal_le_lintegral`, `essSup_expConvRate_le_lintegral`, `coe_essSup_expConvRate_eq_sInf`, `essSup_coe_expConvRate_eq_sInf`, `sInf_prob_eq_one_le_expConvRate_lintegral`, `coe_essSup_expConvRate_eq_sInf_image_real`, `sInf_image_real_prob_eq_one_le_expConvRate_lintegral` |
| Sec. 2 trajectory envelopes & hitting times (lines 276–282) | `measurable_hittingAfter_nat`, `lintegral_toENNReal_eq_tsum_meas_lt`, `ae_expConvRate_le_one_of_ae_tendsto_zero`, `exists_measurable_envelope_of_essSup_expConvRate_lt`, `ae_limsup_hittingAfter_div_abs_log_le_of_essSup` |
| Example 1 (lines 284–292) | `tailIndicatorProcess`, `expConvRate_tailIndicatorProcess`, `hittingAfter_tailIndicatorProcess`, `tendsto_hittingAfter_tailIndicatorProcess_div_abs_log`, `lintegral_hittingAfter_tailIndicatorProcess`, `exists_probMeasure_nat_lintegral_hittingAfter_tailIndicatorProcess_eq_top` |
| Lemma 5 (`\label{HC}`, lines 306–322) | `tailEnvelopeTime`, `measurable_tailEnvelopeTime`, `tailEnvelopeTime_le_iff`, `lt_tailEnvelopeTime_iff`, `lintegral_tailEnvelopeTime_lt_top`, `ae_tailEnvelopeTime_lt_top` |
| Eq. (3), Theorem 4, Eqs. (8)–(9) | `hittingAfter_le_max_tailEnvelopeTime_of_pow_lt`, `lintegral_hittingAfter_lt_top_of_expConvRate_lt_one`, `ae_hittingAfter_lt_top_of_expConvRate_lt_one`, `limsup_lintegral_hittingAfter_div_abs_log_le` |
| Subsec. 3.1 Optimization (lines 347–357) | `hittingAfter_sublevel_eq`, `lintegral_hittingAfter_sublevel_lt_top`, `limsup_lintegral_hittingAfter_sublevel_div_abs_log_le`, `exists_factor_lintegral_hittingAfter_sublevel_le`, `prob_expConvRate_sub_min_le_lintegral`, `exists_tendsto_expConvRate_meas_ge_add_le`, `counterexample_fixed_eps_sublevel_hitting_bound` |
| Subsec. 3.2 Eq. (10), Theorem 6, Eqs. (13)–(15) | `riskSensitiveCriterion`, `exp_mul_riskSensitiveCriterion_eq_expConvRate`, `ae_exp_riskSensitiveCriterion_le_liminf_rpow`, `ae_riskSensitiveCriterion_le_liminf_inv_mul_log`, `hittingAfter_gt_eq_hittingAfter_rpow_lt`, `lintegral_hittingAfter_gt_lt_top_of_riskSensitiveCriterion_pos`, `limsup_lintegral_hittingAfter_gt_div_log_le` |
| Subsec. 3.2 Eqs. (11)–(12), Conclusion 7 | `lintegral_rpow_rpow_inv_le_of_le`, `lintegral_ofReal_rpow_le_of_le`, `riskSensitiveCriterion_mono`, `tendsto_riskSensitiveCriterion_nhdsLT_zero`, `ae_sSup_riskSensitiveCriterion_le_liminf_inv_mul_log`, `lintegral_hittingAfter_gt_lt_top_of_sSup_riskSensitiveCriterion_pos`, `limsup_lintegral_hittingAfter_gt_div_log_le_of_sSup`, `exists_tendsto_riskSensitiveCriterion_nhdsLT_zero` |
| Subsec. 3.3 Estimation (lines 426–431) | `prob_expConvRate_sq_dist_le_and_dist_le`, `prob_expConvRate_dist_le_lintegral`, `ae_expConvRate_dist_le_one_of_tendsto_lintegral`, `lintegral_hittingAfter_ball_lt_top`, `limsup_lintegral_hittingAfter_ball_div_abs_log_le`, `limsup_lintegral_hittingAfter_ball_div_abs_log_le_of_sq` |
