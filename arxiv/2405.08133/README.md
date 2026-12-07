# Lean 4 Formalization of `arXiv:2405.08133`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Torin Greenwood and Tristan Larson, *Asymptotics of bivariate
algebraico-logarithmic generating functions* (`arXiv:2405.08133v1`), compiled from
`FPSAC-Logarithmic-arXiv.tex`.

## Formalization Notes

All items below concern statements in the compiled manuscript
`FPSAC-Logarithmic-arXiv.tex` (`arXiv:2405.08133v1`).
Each discrepancy has a compiling counterexample on genuine mathematical carriers proved under
standard Lean axioms in [`Errata.lean`](Papers/arxiv_2405_08133/Errata.lean) (alongside
[`CatalanGF.lean`](Papers/arxiv_2405_08133/CatalanGF.lean) and
[`NecklaceExample.lean`](Papers/arxiv_2405_08133/NecklaceExample.lean)), together with its
verified repair.

### 1. Intermediate Expansion Signs and Linear Coefficient (Example 1, `eg:Catalan`, line 69)

- **Printed statement (`FPSAC-Logarithmic-arXiv.tex`, L69)**:
  $$\log C(z) = \log 2 + \sqrt{1 - 4z} - \frac{7}{2}(1 - 4z) + O\bigl((1 - 4z)^{3/2}\bigr).$$
  (In addition, line 75 prints `[z^n] D(z)` without the superscript `^{(m)}` present on line 64.)
- **Note**: For $C(z) = \frac{1 - \sqrt{1 - 4z}}{2z} = \frac{2}{1 + \sqrt{1 - 4z}}$, writing $w = \sqrt{1 - 4z}$ gives
  $$\log\frac{2}{1 + w} = \log 2 - \log(1 + w) = \log 2 - w + \frac{1}{2} w^2 + O(w^3) = \log 2 - \sqrt{1 - 4z} + \frac{1}{2}(1 - 4z) + O\bigl((1 - 4z)^{3/2}\bigr).$$
  Hence the printed signs on $\sqrt{1 - 4z}$ and $(1 - 4z)$ are reversed and the coefficient $-\frac{7}{2}$ should be $+\frac{1}{2}$. Note that the final line 70 binomial expansion of $(\log 2 - \sqrt{1 - 4z} + \dots)^m$ and line 75 asymptotic agree with the repaired expansion.
- **Lean 4 counterexample and formalization**: `not_isBigO_paper_line69` ([`CatalanGF.lean`](Papers/arxiv_2405_08133/CatalanGF.lean)),
  `erratum_catalan_line69_disproof` ([`Errata.lean`](Papers/arxiv_2405_08133/Errata.lean)).
- **Repairs**: `log_catalanGF_expansion_isBigO`, `catalanLogPower_expansion_isBigO`, and
  `catalanLogPower_line70_expansion_isBigO` ([`CatalanGF.lean`](Papers/arxiv_2405_08133/CatalanGF.lean)).

### 2. Sign Hypothesis on $H$ at $(0, 0)$ (Theorem 1, `thm:logH`, lines 111–112)

- **Printed statement (`FPSAC-Logarithmic-arXiv.tex`, L111–112)**:
  "Let $H(x, y)$ be an analytic function near the origin whose power series expansion at $(0, 0)$ has non-negative coefficients. Define $\mathcal{V} = \{(x, y) : H(x, y) = 0\}$. Assume that there is a single smooth strictly minimal critical point of $\mathcal{V}$ at $(p, q)$ within the domain of analyticity of $H$ where $p$ and $q$ are real and positive."
- **Note**: If $H(x, y) = \sum_{m, n \ge 0} a_{m, n} x^m y^n$ is analytic on a polydisc containing $(p, q)$ with $p, q > 0$ and satisfies $a_{m, n} \ge 0$ for all $m, n$, then $H(p, q) = 0$ forces $a_{m, n} p^m q^n = 0$ for every $(m, n)$, whence $H \equiv 0$ identically on the polydisc and $H_x(p, q) = 0$, contradicting the smoothness hypothesis $H_x(p, q) \neq 0$. Combinatorial instances have $H(x, y)$ equal to a denominator such as $1 - x - y$ (Example 3, `eg:CyclicInterlaced`), $1 - x - yx^2$ (Example 2, `eg:Necklace`), or $(1 + z - tz)^2 - 4z$ (Example 4, `eg:Narayana`), which satisfy $H(0, 0) > 0$ and $H$ real-valued on real points, rather than $H$ itself having non-negative Taylor coefficients.
- **Lean 4 counterexample and formalization**: `erratum_thm_logH_nonneg_taylor_forces_zero` and
  `erratum_thm_logH_nonneg_taylor_inconsistent` ([`Errata.lean`](Papers/arxiv_2405_08133/Errata.lean)).
- **Repairs**: `SmoothMinimalCritical` replaces the non-negative coefficient hypothesis with `realOn` ($H$ real on real points), `0 < (H 0 0).re`, and `strictly_minimal` on `Metric.closedBall 0 p ×ˢ Metric.closedBall 0 q` ([`Defs.lean`](Papers/arxiv_2405_08133/Defs.lean)), under which `SmoothMinimalCritical.thm_logH_*` hold ([`MainTheorem.lean`](Papers/arxiv_2405_08133/MainTheorem.lean)).

### 3. Printed Algebraic Prefactor in Necklace Asymptotics (Example 2, `eg:Necklace`, lines 168 & 170)

- **Printed statement (`FPSAC-Logarithmic-arXiv.tex`, L168 & L170)**:
  $$[x^{\ell n} y^n] N(x, y) \sim \frac{n^{-3/2} \ell^{5/2}}{\sqrt{2\pi}} \frac{(\ell - 1)^{(2\ell n - 2n + 3)/2}}{(\ell - 2)^{(2\ell n - 4n + 9)/2}}, \qquad [x^{pn} y^n] N(x, y) \sim 18 n^{-3/2} 4^n \sqrt{\frac{3}{\pi}} \quad (\ell = 3).$$
  (Line 170 also writes `[x^{pn} y^n]` for `[x^{\ell n} y^n]`.)
- **Note**: For $H_1(x, y) = 1 - x - yx^2$, the critical point $(p_1, q_1) = (\frac{\ell - 2}{\ell - 1}, \frac{\ell - 1}{(\ell - 2)^2})$ gives $-(q_1^2 M) = \frac{(\ell - 1)(\ell - 2)}{\ell^3}$ (whose $\ell^3$ denominator cancels the $\ell^{-3/2}$ from $r^{-3/2} = (\ell n)^{-3/2}$) and $p_1^{-\ell n} q_1^{-n} = \frac{(\ell - 1)^{(\ell - 1)n}}{(\ell - 2)^{(\ell - 2)n}}$, so applying the $\alpha = 0, \beta = 1$ corollary of Theorem 1 (`thm:logH`) at $r = \ell n$ yields
  $$[x^{\ell n} y^n] N(x, y) \sim \frac{n^{-3/2}}{\sqrt{2\pi}} \frac{(\ell - 1)^{(\ell - 1)n - 1/2}}{(\ell - 2)^{(\ell - 2)n + 1/2}}.$$
  The printed displays on lines 168 and 170 are larger by the factor $\frac{\ell^{5/2} (\ell - 1)^2}{(\ell - 2)^4} > 1$, which equals $36 \sqrt{3}$ at $\ell = 3$. Notably, at $\ell = 3$ the amended formula gives $\frac{n^{-3/2} 4^n}{2\sqrt{\pi}}$, whose evaluation at $n = 75$ is $\approx 6.199 \times 10^{41}$—matching the numerical value reported by the authors on line 171 (`6.199 × 10^{41}`, $0.167\%$ error from the exact coefficient), whereas `18 n^{-3/2} 4^n √(3/π)` evaluates to $3.865 \times 10^{43}$.
- **Lean 4 counterexample and formalization**: `not_isEquivalent_necklacePrintedL168`, `not_isEquivalent_necklacePrintedL170`
  ([`NecklaceExample.lean`](Papers/arxiv_2405_08133/NecklaceExample.lean)), `erratum_necklace_printed_ratio_gt_one`,
  `erratum_necklace_printed_ratio_three`, `erratum_necklace_printed_L170_disproof`
  ([`Errata.lean`](Papers/arxiv_2405_08133/Errata.lean)).
- **Repairs**: `necklaceAsymptotic`, `bivarCoeff_necklaceGF_ray_isEquivalent`,
  `card_noAdjWhiteNecklace_isEquivalent`, `necklaceAsymptotic_three`, and
  `card_noAdjWhiteNecklace_three_isEquivalent` ([`NecklaceExample.lean`](Papers/arxiv_2405_08133/NecklaceExample.lean)).

### 4. Coordinate-Change Typo `(v - 2)^2` (Lemma 1, `lem:Product`, line 261)

- **Printed statement (`FPSAC-Logarithmic-arXiv.tex`, L261)**:
  The left-hand integral writes $(u - \chi_1 (v - q) - \chi_2 (v - 2)^2)^{-r - 1}$.
- **Note**: Substituting $(v - q)^2$ by $(v - 2)^2$ fails to map $(u, v) = (p, q)$ back to $x = p$ whenever $q \neq 2$ and $\chi_2 \neq 0$, breaking agreement with the change of variables in Step 1 (line 236).
- **Lean 4 counterexample and formalization**: `erratum_lem_product_printed_two_typo` ([`Errata.lean`](Papers/arxiv_2405_08133/Errata.lean), instantiated on `H = necklaceDenom 1` at `ℓ = 4`, `p = 2 / 3`, `q = 3 / 4`).
- **Repairs**: `changeVarX` ([`Defs.lean`](Papers/arxiv_2405_08133/Defs.lean)), `SmoothMinimalCritical.product_integrand_eq_mul_KLN`,
  and `SmoothMinimalCritical.lem_product_isEquivalent` ([`MainTheorem.lean`](Papers/arxiv_2405_08133/MainTheorem.lean)).

### 5. Omitted Exponent `^k` in `\mathcal{E}_j` (Lemma 4, `lem:uInt`, line 316)

- **Printed statement (`FPSAC-Logarithmic-arXiv.tex`, L316)**:
  $$\mathcal{E}_j = \sum_{k=0}^j \binom{\beta}{j} \binom{j}{k} \log\left(\frac{-1}{p H_x(p, q)}\right) \Gamma(\alpha) \left.\frac{\mathrm{d}^{j-k}}{\mathrm{d}t^{j-k}}\frac{1}{\Gamma(t)}\right|_{t=\alpha}.$$
- **Note**: The factor $\log\bigl(-1 / (p H_x(p, q))\bigr)$ is missing the exponent ${}^k$, unlike Theorem 1 (`thm:logH`, line 123) and the binomial reindexing proof of Lemma 4 (`lem:uInt`) itself (lines 331–345).
- **Lean 4 counterexample and formalization**: `errCoeffPrintedL316` and `erratum_lem_uInt_missing_log_power`
  ([`Errata.lean`](Papers/arxiv_2405_08133/Errata.lean), evaluated on `necklaceDenom 1` at `ℓ = 3`, `p = 1 / 2`, `q = 2`, `α = 1`, `β = 1`, `j = 1`).
- **Repairs**: `errCoeff` and `errCoeffDivGamma` ([`Defs.lean`](Papers/arxiv_2405_08133/Defs.lean)), and
  `lem_uInt_isEquivalent` ([`UnivariateIntegrals.lean`](Papers/arxiv_2405_08133/UnivariateIntegrals.lean)).

## Source & Attribution

- **Title**: *Asymptotics of bivariate algebraico-logarithmic generating functions*
- **Author(s)**: Torin Greenwood, Tristan Larson
- **Copyright**: Copyright © 2024 Torin Greenwood, Tristan Larson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08133 (`arXiv:2405.08133v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

All definitions, intermediate analytic and combinatorial steps, main theorems, and worked examples
from the compiled preprint (`FPSAC-Logarithmic-arXiv.tex`, up to `\end{document}`) are verified
in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry` and zero extra axioms:

- **Main Theorem (Theorem 1, `thm:logH`) and `α = 0` Corollary**: proved in uniform bounded-deviation ray
  form (`|r - λ s| ≤ B`), finite series, `tsum`, leading-term, and real-parameter forms,
  including logarithmic poles `log (1 / H) = -log H` (`MainTheorem.lean`).
- **Proof-Sketch Components (Steps 1–4)**: coordinate change `tildeH` and Taylor vanishing
  (`ContourStep.lean`), analytic implicit curve and Lemma 2 (`lem:CorrectionN`, `ImplicitCurve.lean`),
  `K · L · N` factorization and Lemma 1 (`lem:Product`, `MainTheorem.lean`), uniform Fourier–Laplace saddle
  integration Lemma 3 (`lem:vInt`, `VSaddleIntegral.lean`), Flajolet–Odlyzko logarithmic transfer and
  Hankel integral Lemma 4 (`lem:uInt`, `UnivariateIntegrals.lean`, using reusable transfer theorems in
  `PaperLib.Combinatorics.Analytic.LogarithmicSingularity`), and the bivariate transfer engine
  (`BivariateTransfer.lean`).
- **Worked Examples and Figure Witnesses**:
  - Example 1 (`eg:Catalan`): `C(z)` analyticity on a rescaled Δ-domain, local singular expansion, `[z^n] (log C(z))^m` asymptotics, and exact `[z^n] log C(z) = binom(2n, n) / (2n)` (`CatalanGF.lean`, `CatalanExample.lean`).
  - Example 2 (`eg:Necklace`) & Figure 1 (`fig:Necklace`): Burnside enumeration of no-adjacent-white necklaces (including the `(5, 2)` figure witness), `N(x, y)` analyticity, critical-point minimality, exponential tail dominance, and ray asymptotics (`NecklaceCombinatorics.lean`, `NecklaceExample.lean`).
  - Example 3 (`eg:CyclicInterlaced`) & Figure 2 (`fig:NarayanaNumberRing`, left): bicolored circular arrangements (`CyclicInterlacedPerm`, exact count `(n + m - 1)!`, `(6, 4)` benchmark `362880`), exponential GF `log (1 / (1 - x - y))`, and ray asymptotics (`CyclicInterlacedExample.lean`).
  - Example 4 (`eg:Narayana`) & Figure 2 (`fig:NarayanaNumberRing`, right): Dyck-path peak counts equaling `Nat.narayanaNumber` (`(7, 4)` witness `175`), symbolic-method quadratic relations, strict minimality of `(1 + z - tz)^2 - 4z`, local square-root expansion, and bivariate asymptotics of `(log N(z, t))^r` (`NarayanaCombinatorics.lean`, `NarayanaExample.lean`).
- **Source Statement Discrepancies (`## Formalization Notes`)**: five minor compiled-source discrepancies (the
  intermediate expansion in Example 1, non-negative Taylor series hypothesis on `H` in Theorem 1,
  an extraneous constant factor in the closed-form display of Example 2, the `(v - 2)^2` typo
  in Lemma 1, and the omitted `^k` exponent in Lemma 4) have compiling counterexamples on
  genuine carriers (`Errata.lean`, `CatalanGF.lean`, `NecklaceExample.lean`) alongside repaired
  theorems.
- **Outside Mathematical Theorem Scope**: historical/motivational commentary, empirical numerical
  percentage plots (`plot.pdf`), and high-level pipeline graphics (`ACSV-Pipeline.pdf`) are
  expository and do not constitute formal theorem statements.

## Module Map

| Module | Contents & Key Declarations |
|:--- |:--- |
| `Papers/arxiv_2405_08133.lean` | Root export module re-exporting all 16 sub-modules |
| `Papers/arxiv_2405_08133/Defs.lean` | `partialX/Y/XX/XY/YY`, `chi1`, `chi2`, `saddleM`, `changeVarX`, `tildeH`, `errCoeff`, `errCoeffDivGamma`, `correctionK/L/N`, `SmoothMinimalCritical`, `bivarCoeff`, `branchLogH`, `logHIntegrand`, `mainTerm` |
| `Papers/arxiv_2405_08133/StirlingAsymptotics.lean` | `log_stirlingSeq_sub_log_sqrt_pi_{nonneg,le}`, `stirlingSeq_sub_sqrt_pi_isBigO`, `multichoose_neg_one_half_isBigO` |
| `Papers/arxiv_2405_08133/ContourStep.lean` | `H_pos_of_real_nonneg`, `partialX_re_neg`, `tildeH_crit_zero`, `deriv_{u,v,2_v}_tildeH_self`, `branchLogH_zero_left_eq_log`, `analyticOnNhd_branchLogH_zero_left` |
| `Papers/arxiv_2405_08133/CatalanGF.lean` | `hasFPowerSeriesOnBall_of_hasSum_ball`, `catalanGF`, `catalanLogPower`, `log_catalanGF_expansion_isBigO`, `catalanLogPower_expansion_isBigO`, `not_isBigO_paper_line69` |
| `Papers/arxiv_2405_08133/CatalanExample.lean` | `catalanLogPower_taylorCoeff_asymptotic`, `catalanLogPower_leadingCoeff_ne_zero`, `catalanLogPower_one_taylorCoeff` |
| `Papers/arxiv_2405_08133/VSaddleIntegral.lean` | `uniform_fourierLaplace_saddle_integral`, `uniform_vSaddle_of_curve`, `lem_vInt` |
| `Papers/arxiv_2405_08133/UnivariateIntegrals.lean` | `sum_choose_errCoeffDivGamma`, `analyticOnNhd_uHankelIntegrand`, `lem_uInt_isEquivalent`, `lem_uInt_tsum_isEquivalent`, `lem_uInt_alpha_zero_isEquivalent` |
| `Papers/arxiv_2405_08133/ImplicitCurve.lean` | `implicitCritX`, `implicitCritU`, `exists_unique_zero_implicitCritX`, `exists_norm_implicitCritU_sub_p_le`, `saddleM_re_neg`, `correction{K,L,N}_tendsto_one` |
| `Papers/arxiv_2405_08133/BivariateTransfer.lean` | `bivarCoeff_mul_logHIntegrand_eq_circleIntegral`, `bivarCoeff_mul_logHIntegrand_asymptotic`, `bivarCoeff_logHIntegrand_asymptotic` |
| `Papers/arxiv_2405_08133/MainTheorem.lean` | `SmoothMinimalCritical.thm_logH_{uniform,isEquivalent,tsum_isEquivalent,leading_isEquivalent,real}`, `thm_logH_alpha_zero_{uniform,isEquivalent}`, `bivarCoeff_neg_branchLogH_isEquivalent`, `lem_vInt`, `product_integrand_eq_mul_KLN`, `lem_product_{isEquivalent,alpha_zero_isEquivalent}` |
| `Papers/arxiv_2405_08133/NecklaceCombinatorics.lean` | `NoAdjWhiteWord`, `NoAdjWhiteNecklace`, `card_noAdjWhiteNecklace_{eq_sum,five_two}`, `necklaceGF`, `necklaceTail`, `smoothMinimalCritical_necklaceDenom`, `exists_exp_bound_bivarCoeff_necklaceTail` |
| `Papers/arxiv_2405_08133/NecklaceExample.lean` | `bivarCoeff_necklaceGF_isEquivalent`, `necklaceAsymptotic`, `card_noAdjWhiteNecklace_{isEquivalent,three_isEquivalent}`, `not_isEquivalent_necklacePrintedL168`, `not_isEquivalent_necklacePrintedL170` |
| `Papers/arxiv_2405_08133/CyclicInterlacedExample.lean` | `CyclicInterlacedPerm`, `card_cyclicInterlacedPerm_{eq_factorial_sub_one,six_four}`, `cyclicInterlacedGF`, `smoothMinimalCritical_cyclicInterlacedDenom`, `bivarCoeff_cyclicInterlacedGF_{isEquivalent,exact_ray_isEquivalent,ray_isEquivalent,floor_ray_isEquivalent}` |
| `Papers/arxiv_2405_08133/NarayanaCombinatorics.lean` | `dyckPeakCount`, `dyckPeakCount_eq_narayanaNumber`, `narayanaNumber_fig_witness`, `narayanaRadicand`, `narayanaGF`, `hasSum_narayanaGF`, `narayanaRadicand_strictly_minimal`, `smoothMinimalCritical_narayanaRadicand` |
| `Papers/arxiv_2405_08133/NarayanaExample.lean` | `narayana_log_pow_local_expansion`, `bivarCoeff_log_narayanaGF_pow_isEquivalent`, `bivarCoeff_log_narayanaGF_pow_ray_isEquivalent` |
| `Papers/arxiv_2405_08133/Errata.lean` | `erratum_catalan_line69_disproof`, `erratum_thm_logH_nonneg_taylor_{forces_zero,inconsistent}`, `erratum_necklace_printed_ratio_{gt_one,three}`, `erratum_necklace_printed_L170_disproof`, `erratum_lem_product_printed_two_typo`, `errCoeffPrintedL316`, `erratum_lem_uInt_missing_log_power` |
