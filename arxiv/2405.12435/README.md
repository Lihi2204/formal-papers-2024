# Avoidance of vincular patterns by Catalan words (`arXiv:2405.12435v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Toufik Mansour and Mark Shattuck, *Avoidance of vincular patterns by
Catalan words* (`arXiv:2405.12435v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

This section records statement-level discrepancies found in the compiled LaTeX source of
Toufik Mansour and Mark Shattuck, *Avoidance of vincular patterns by Catalan words*
(`arXiv:2405.12435v2`, `main.tex`).

### 1. Theorem 3.3 (`main.tex:668`): denominator typo `2t(1-3x+t^2)` for `2t(1-3t+t^2)`

- **Source location**: `main.tex:668` (`arXiv:2405.12435v2`, Theorem 3.3).
- **Printed statement**:
  $$x(t) = \frac{1 - 3t + 2t^2 - t^3 - \sqrt{1 - 10t + 37t^2 - 62t^3 + 46t^4 - 12t^5 + t^6}}{2t(1 - 3x + t^2)}.$$
- **Issue**: The denominator prints the unbound variable `x` inside `2t(1 - 3x + t^2)` instead
  of `t`. The kernel equation $k(t; x) = 1 + \frac{x^2 t}{1 - x} + \frac{x t^3}{(1-t)(1-2t)} = 0$
  clears denominators to the quadratic in $x$:
  $$t(1 - 3t + t^2) x^2 - (1 - 3t + 2t^2 - t^3) x + (1 - t)(1 - 2t) = 0,$$
  whose leading coefficient is $t(1 - 3t + t^2)$, giving the denominator $2t(1 - 3t + t^2)$
  rather than $2t(1 - 3x + t^2)$.
- **Formal counterexample**: Proved under standard Lean axioms in
  `Papers.arxiv_2405_12435.errata_21_3thm_denom_counterexample`
  (`Papers/arxiv_2405_12435/DescentTop213.lean`). At $t = 1/32 \in (0, 1/16)$:
  1. Reading the printed formula as a fixed-point equation for $x$, there is no real solution
     $x_{\mathrm{val}} \in \mathbb{R}$.
  2. Evaluating the printed denominator at the true root $x(t)$ gives a value $x_{\mathrm{bad}} < 0$
     with $k(t; x_{\mathrm{bad}}) \neq 0$, convergent numerator and denominator series, nonzero outer
     denominator, and strictly negative right-hand side, whereas
     $\sum_{n \ge 1} c_n(21\text{-}3) t^n > 0$.
- **Formalized statement**: Using the corrected root
  $$x(t) = \frac{1 - 3t + 2t^2 - t^3 - \sqrt{1 - 10t + 37t^2 - 62t^3 + 46t^4 - 12t^5 + t^6}}{2t(1 - 3t + t^2)}$$
  (`Papers.arxiv_2405_12435.x213` / `Papers.arxiv_2405_12435.x213Series`), Theorem 3.3
  (Equation (43)) holds both as a convergent real generating function on $(0, 1/16)$
  (`Papers.arxiv_2405_12435.c21_213_real_gf_eq`) and as a formal power series identity in
  `ℚ⟦X⟧` (`Papers.arxiv_2405_12435.catalanAvoid21Series_213_eq`).

## Source & Attribution

- **Title**: *Avoidance of vincular patterns by Catalan words*
- **Author(s)**: Toufik Mansour, Mark Shattuck
- **Copyright**: Copyright © 2024 Toufik Mansour, Mark Shattuck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12435 (`arXiv:2405.12435v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from
  the source preprint. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope

- Every compiled definition, lemma, proposition, and theorem in
  `main.tex` (34 numbered items: 3 propositions, 19 lemmas,
  12 theorems, plus the Section 1 Catalan/Dyck bijection and trivial pattern cases `2-13` and
  `13-2`) is formalized in `namespace Papers.arxiv_2405_12435` and re-exported by
  `Papers/arxiv_2405_12435.lean`.
- All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- One statement-level typographical slip in Theorem 3.3 (`main.tex:668`,
  printing `2t(1 - 3x + t^2)` instead of `2t(1 - 3t + t^2)` in the denominator of `x(t)`) is
  documented in `## Formalization Notes` with a formal counterexample
  (`Papers.arxiv_2405_12435.errata_21_3thm_denom_counterexample`) and repaired formal and
  analytic generating function proofs.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2405_12435.lean` | Umbrella re-exporting all 21 submodules |
| `Basic.lean` | Catalan words (`IsCatalanWord`, `catalanWords`), bijection with `DyckWord`, vincular & classical avoidance (`AvoidsVincular12`, `AvoidsVincular21`, `AvoidsClassical3`, `AvoidsLevels`), `c12`, `c21`, formal series, Motzkin left-factors (`motzkinLeftFactor`) |
| `SeriesEval.lean` | `4^n` growth bounds (`c12_le_four_pow`, `c21_le_four_pow`) and real evaluation API (`AbsSummableAt`, `evalAt`, `evalAt_inverse`, `evalAt_posSqrt`, `hasSum_catalanAvoid12Series_real`, `hasSum_catalanAvoid21Series_real`) |
| `DirectCases.lean` | Section 2.1 (`1-32`, `1-22`, `2-31`: Theorems 2.1–2.2) and Section 3.1 (`22-1`, `32-1`: Theorem 3.1) |
| `ClassicalEquiv.lean` | Vincular–classical equivalences and closed forms for `1-12`, `1-21`, `1-23`, `12-1`, `12-2`, `12-3` (Propositions 2.1 & 3.1) |
| `ClassicalCounting.lean` | Closed forms for `2-12`, `3-12`, `23-1` (Propositions 2.1 & 3.1) and the joint-statistic bijection `c_n(11-1) = c_n(1-11)` (Proposition 3.2) |
| `StepWordSeries.lean` | Level-free `m`-ary step word families and formal series recurrences `HSeries`, `JSeries`, `GSeries`, `KSeries`, `QSeries`, `PSeries` |
| `Chebyshev111_211.lean` | Section 2.3 (`1-11` and `2-11`): Chebyshev `U` formulas for `H_m`, `J_m`, `G_m`, `Q_m`, `P_m` and generating functions (Lemmas 2.3–2.6, Theorems 2.5–2.6) |
| `MaxLast221Rec.lean` | Section 2.2 (`2-21`): combinatorial recurrence (Lemma 2.1) and formal power series GF (Theorem 2.3) |
| `MaxLast221.lean` | Section 2.2 (`2-21`): real convergent GF, bivariate functional equation, and kernel solution (Theorem 2.3) |
| `MaxLast321Rec.lean` | Section 2.2 (`3-21`): combinatorial recurrence (Lemma 2.2) and formal power series GF (Theorem 2.4) |
| `MaxLast321.lean` | Section 2.2 (`3-21`): real convergent GF, bivariate functional equation, and kernel solution (Theorem 2.4) |
| `DescentTopComb.lean` | Shared descent-top combinatorics and `weakIncStepWords` partition identities for Section 3.2 |
| `DescentTopSeries.lean` | Shared bivariate generating-function and series-norm infrastructure for Section 3.2 |
| `DescentTop212.lean` | Section 3.2 (`21-2`): recurrence (Lemma 3.1), functional equation (Lemma 3.2), real and formal GF (Theorem 3.2) |
| `DescentTop213.lean` | Section 3.2 (`21-3`): recurrence (Lemma 3.3), functional equation (Lemma 3.4), repaired real and formal GF (Theorem 3.3), and formalization notes counterexample |
| `OnesRuns312Rec.lean` | Section 3.3 (`31-2`): runs-of-`1`s recurrence (Lemma 3.5) and trivariate series convergence |
| `OnesRuns312.lean` | Section 3.3 (`31-2`): trivariate functional equation (Lemma 3.6) and formal/real Chebyshev `U` GF (Theorem 3.4) |
| `FirstLevel112Rec.lean` | Section 3.4 (`11-2`): recurrences for `m_n(a)` and `p_n(a,b)` (Lemma 3.7) and first-level decomposition (Lemma 3.8) |
| `FirstLevel112.lean` | Section 3.4 (`11-2`): functional equations (Lemma 3.9), explicit kernel/iterated formulas (Lemma 3.10), and real GF (Theorem 3.5) |
| `DescentBottom211Rec.lean` | Section 3.5 (`21-1`): descent-bottom recurrence (Lemma 3.11), `r_6(4,2) = 7`, and finite-difference identities for Lemma 3.12 |
| `DescentBottom211.lean` | Section 3.5 (`21-1`): shifted-index GF identity (Lemma 3.12), functional equation (Lemma 3.13), and continued-fraction GF equation (Theorem 3.6) |

## Paper-to-Lean Result Index

All declarations live in `namespace Papers.arxiv_2405_12435`.

- **Proposition 2.1**: `c12_112_eq`, `c12_121_eq`, `c12_123_eq` (`ClassicalEquiv.lean`), `c12_212_eq`, `c12_312_eq` (`ClassicalCounting.lean`)
- **Theorem 2.1**: `c12_132_eq_fib` (`DirectCases.lean`)
- **Theorem 2.2**: `c12_122_eq_motzkin`, `c12_231_eq_motzkinLeftFactor` (`DirectCases.lean`)
- **Lemma 2.1**: `u221_rec_lt`, `u221_rec_diag` (`MaxLast221Rec.lean`)
- **Theorem 2.3**: `catalanAvoid12Series_221_eq_tsum` (`MaxLast221Rec.lean`), `c12_221_real_gf_eq`, `u221Bivar_explicit_eq` (`MaxLast221.lean`)
- **Lemma 2.2**: `v321_rec_lt`, `v321_rec_diag` (`MaxLast321Rec.lean`)
- **Theorem 2.4**: `catalanAvoid12Series_321_eq_tsum` (`MaxLast321Rec.lean`), `c12_321_real_gf_eq`, `v321Bivar_explicit_eq` (`MaxLast321.lean`)
- **Lemmas 2.3–2.6**: `evalAt_HSeries_eq_chebyshevU`, `evalAt_JSeries_eq_chebyshevU`, `evalAt_GSeries_eq_chebyshevU`, `evalAt_QSeries_eq_chebyshevU` (and `hasSum_*_eq_chebyshevU`, `*_eq_recipS`, `Chebyshev111_211.lean`)
- **Theorem 2.5**: `c12_111_real_gf_eq_chebyshevU`, `tsum_c12_111_eq_chebyshevU`, `hasSum_catalanAvoid12Series_111_recipS` (`Chebyshev111_211.lean`)
- **Theorem 2.6**: `c12_211_real_gf_eq_chebyshevU`, `tsum_c12_211_eq_chebyshevU`, `hasSum_catalanAvoid12Series_211_recipS` (`Chebyshev111_211.lean`)
- **Proposition 3.1**: `c21_121_eq`, `c21_123_eq`, `c21_122_eq` (`ClassicalEquiv.lean`), `c21_231_eq` (`ClassicalCounting.lean`)
- **Proposition 3.2**: `c21_111_eq_c12_111`, `card_catalanAvoid21_111_maxLetter_eq`, `card_catalanAvoid21_111_lastLetter_eq` (`ClassicalCounting.lean`)
- **Theorem 3.1**: `c21_221_eq_motzkinLeftFactor`, `two_mul_c21_321_eq`, `c21_321_eq` (`DirectCases.lean`)
- **Lemmas 3.1–3.2 & Theorem 3.2**: `u212_rec_int`, `u212Bivar_func_eq`, `c21_212_real_gf_eq`, `catalanAvoid21Series_212_eq` (`DescentTop212.lean`)
- **Lemmas 3.3–3.4 & Theorem 3.3**: `v213_rec_int`, `v213Bivar_func_eq`, `c21_213_real_gf_eq`, `catalanAvoid21Series_213_eq`, `errata_21_3thm_denom_counterexample` (`DescentTop213.lean`)
- **Lemmas 3.5–3.6 & Theorem 3.4**: `w312_rec` (`OnesRuns312Rec.lean`), `w312Trivar_eq`, `hasSum_catalanAvoid21Series_312`, `c21_312_real_gf_eq_chebyshevU`, `tsum_c21_312_eq_chebyshevU` (`OnesRuns312.lean`)
- **Lemmas 3.7–3.10 & Theorem 3.5**: `m112_rec`, `p112Start_rec`, `c21_112_eq_motzkin_add_sum` (`FirstLevel112Rec.lean`), `m112GF_func_eq`, `p112GF_func_eq`, `m112GF_eq`, `hasSum_p112GF_one`, `p112GF_one_eq`, `hasSum_c21_112`, `tsum_c21_112_eq` (`FirstLevel112.lean`)
- **Lemmas 3.11–3.13 & Theorem 3.6**: `r211_rec_gt_one`, `r211_rec_one`, `r211_alt_sum_int`, `sum_r211_alt_sum_int` (`DescentBottom211Rec.lean`), `hasSum_r211_shift`, `tsum_r211_shift`, `R211MaxGF_eq_add_R211GF`, `R211GF_func_eq`, `R211MaxGF_eq_contFrac`, `R211MaxGF_one_eq`, `R211MaxGF_one_eq_evalAt` (`DescentBottom211.lean`)
