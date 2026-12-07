# `arxiv-2408.06269`: Testing the Isotropic Cauchy Hypothesis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jihad Fahs, Ibrahim Abou-Faycal, and Ibrahim Issa, *"Testing the Isotropic
Cauchy Hypothesis"* (`arXiv:2408.06269v1`, *Entropy* 2024, 26(12), DOI `10.3390/e26121084`).

## Formalization Notes

This document records statement discrepancies identified in the compiled source text
`Arxiv.tex` (`arXiv:2408.06269v1`) together with the formally
verified counterexamples and amended theorems in `Papers/arxiv-2408.06269/`. All counterexamples
and amended theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Theorem 1: Scale Constant $C$ in Bayesian Error Asymptotics

- **Source location**: `Arxiv.tex:279–284` (Theorem 1, Eq. (3)).
- **Source statement**: Defines $\tilde{\eta} := \frac{\pi_C}{\pi_G}$ and
  $$C := \sqrt{\frac{1}{\tilde{\eta}} \, \frac{\xi}{2}} \, e^{\frac{1}{2 \xi^2}},$$
  and states that for the MAP detector at threshold $\tilde{\eta}$,
  $$1 - P_D \sim \sqrt{\frac{2}{\pi}} \, \frac{1}{\tilde{\eta}} \sqrt{\frac{\ln (C n)}{C n}},
  \qquad P_F \sim \sqrt{\frac{2}{\pi}} \, \frac{1}{\sqrt{(C n) \ln (C n)}},
  \qquad P_e \sim \sqrt{\frac{2}{\pi}} \, \frac{\pi_C}{\tilde{\eta}} \sqrt{\frac{\ln (C n)}{C n}}.$$
- **Note**: From Lemma 1 and $\eta_{\max} \sim e^{1/\xi^2}
  \frac{\xi}{2} \sqrt{n}$ (`Arxiv.tex:384`), we have $\frac{\eta_{\max}}{\tilde{\eta}} \sim
  \sqrt{C_{\mathrm{true}} n}$ and $2 \ln(\eta_{\max} / \tilde{\eta}) \sim \ln(C_{\mathrm{true}} n)$
  with
  $$C_{\mathrm{true}} = \left(\frac{\xi}{2 \tilde{\eta}} \, e^{\frac{1}{\xi^2}}\right)^2.$$
  The source definition (`paperBayesConst`) equals $C_{\mathrm{true}}^{1/4}$ (carrying a square root
  instead of a square). Dividing $1 - P_D$, $P_F$, and $P_e$ by the expressions evaluated with
  `paperBayesConst` therefore converges to $\sqrt{C_{\mathrm{paper}} / C_{\mathrm{true}}} \ne 1$
  whenever $C_{\mathrm{paper}} \ne C_{\mathrm{true}}$. (The unnormalized growth rate $P_e =
  \Theta(\sqrt{\ln n / n})$ is unaffected.)
- **Formal counterexamples (`Papers/arxiv-2408.06269/BayesianTheorem.lean`)**:
  - `Papers.arxiv_2408_06269.paperBayesConst`: literal definition from `Arxiv.tex:279`.
  - `Papers.arxiv_2408_06269.paperBayesConst_pow_four_eq`: establishes
    `paperBayesConst σ γ πG ^ 4 = bayesScaleConst σ γ πG`.
  - `Papers.arxiv_2408_06269.tendsto_pMiss_div_paperBayesExpr`,
    `Papers.arxiv_2408_06269.tendsto_pFalseAlarm_div_paperBayesExpr`,
    `Papers.arxiv_2408_06269.tendsto_bayesError_div_paperBayesExpr`: prove convergence of all
    three ratios with `paperBayesConst` to `√(paperBayesConst σ γ πG / bayesScaleConst σ γ πG)`.
  - `Papers.arxiv_2408_06269.not_forall_theorem1_paperBayesConst`,
    `Papers.arxiv_2408_06269.not_forall_theorem1_pFalseAlarm_paperBayesConst`,
    `Papers.arxiv_2408_06269.not_forall_theorem1_bayesError_paperBayesConst`: formal refutations at
    the genuine witness $\sigma = 1$, $\gamma = \sqrt{2}$, $\pi_G = 1/2$.
- **Adjusted formulation (`Papers/arxiv-2408.06269/BayesianTheorem.lean`)**:
  - `Papers.arxiv_2408_06269.bayesScaleConst`: defines $C_{\mathrm{true}} = \big(\frac{\xi}{2
    \tilde{\eta}} \exp(1 / \xi^2)\big)^2$.
  - `Papers.arxiv_2408_06269.tendsto_pMiss_bayes`,
    `Papers.arxiv_2408_06269.tendsto_pFalseAlarm_bayes`,
    `Papers.arxiv_2408_06269.tendsto_bayesError_bayes`,
    `Papers.arxiv_2408_06269.theorem1_bayes_asymptotics`: exact asymptotic equivalences using
    `bayesScaleConst`.

---

### 2. Appendix B, Example 2: Spurious $\sqrt{2/\pi}$ Factor in $P_F$

- **Source location**: `Arxiv.tex:1402–1404` (Appendix B,
  Example 2).
- **Source statement**: Evaluates Eq. (53) as
  $$P_F \sim \sqrt{\frac{2}{\pi}} \, \frac{e^{-\frac{(2 i_0(n) - n - 2)^2}{2 n}}}
  {\frac{2 i_0(n) - n - 2}{\sqrt{n}}} \sim \sqrt{\frac{2}{\pi}} \, \frac{1}{\sqrt{n \ln n}}.$$
- **Note**: Substituting only the first-order asymptotic $\frac{2 i_0(n) - n}{\sqrt{n}} \sim
  \sqrt{\ln n}$ (`Arxiv.tex:1382`) into the exponent drops the $O(1)$
  subleading correction coming from the defining threshold relation $\binom{n}{i_0(n)} \sim
  \frac{2^n}{n + 1}$. By Stirling's approximation (`Arxiv.tex:1388`),
  $\sqrt{\frac{2}{\pi}} \frac{1}{\sqrt{n}} e^{-\frac{(2 i_0(n) - n)^2}{2n}} \sim \frac{1}{n}$,
  so $e^{-\frac{(2 i_0(n) - n)^2}{2n}} \sim \sqrt{\frac{\pi}{2}} \frac{1}{\sqrt{n}}$ rather than
  $\frac{1}{\sqrt{n}}$. Multiplying by $\sqrt{2/\pi}$ and dividing by $\frac{2 i_0(n) - n - 2}{\sqrt{n}}
  \sim \sqrt{\ln n}$ cancels $\sqrt{2/\pi}$ against $\sqrt{\pi/2}$, giving the true asymptotic
  $$P_F \sim \frac{1}{\sqrt{n \ln n}}.$$
- **Formal counterexample (`Papers/arxiv-2408.06269/BetaBinomialAsymptotics.lean`)**:
  - `Papers.arxiv_2408_06269.not_tendsto_ex2PFalseAlarm_div_paper`: proves that
    `ex2PFalseAlarm n / (Real.sqrt (2 / Real.pi) / Real.sqrt ((n : ℝ) * Real.log n))` does not
    tend to `1` as `n → ∞` (its limit is $\sqrt{\pi/2} \ne 1$).
- **Adjusted formulation (`Papers/arxiv-2408.06269/BetaBinomialAsymptotics.lean`)**:
  - `Papers.arxiv_2408_06269.tendsto_ex2PFalseAlarm_div`: proves
    `ex2PFalseAlarm n * Real.sqrt ((n : ℝ) * Real.log n) → 1`.

---

### 3. Appendix B, Example 2: Exact Cardinality in $1 - P_D$

- **Source location**: `Arxiv.tex:1417` (Appendix B, Example 2).
- **Source statement**: Evaluates the finite sum of uniform weights $b_n(i) = \frac{1}{n + 1}$ over
  $n - i_0(n) + 1 \le i \le i_0(n) - 1$ (`Arxiv.tex:1416`) as
  $$1 - P_D = \sum_{i = n - i_0(n) + 1}^{i_0(n) - 1} b_n(i) = \frac{1}{n + 1}\,(2 i_0(n) - n - 2).$$
- **Note**: The discrete interval $\{n - i_0(n) + 1, \dots, i_0(n) - 1\}$ has cardinality
  $(i_0(n) - 1) - (n - i_0(n) + 1) + 1 = 2 i_0(n) - n - 1$ for every $n \ge 2$, rather than
  $2 i_0(n) - n - 2$. At $n = 2$, $i_0(2) = 2$ (since $\binom{2}{1} = 2 > 2^2 / 3$), so the true
  missed-detection probability is $1 - P_D = 1/3$ whereas $(2 i_0(2) - 2 - 2)/(2 + 1) = 0$.
- **Formal counterexample (`Papers/arxiv-2408.06269/BetaBinomialExample.lean`)**:
  - `Papers.arxiv_2408_06269.ex2PMiss_two_ne_paper`: proves
    `ex2PMiss 2 = 1 / 3` while `(2 * (ex2ThresholdIdx 2 : ℝ) - 2 - 2) / (2 + 1) = 0`.
- **Adjusted formulation (`Papers/arxiv-2408.06269/BetaBinomialExample.lean` & `BetaBinomialAsymptotics.lean`)**:
  - `Papers.arxiv_2408_06269.ex2PMiss_eq`: proves `ex2PMiss n = (2 * ex2ThresholdIdx n - n - 1) / (n + 1)`
    for all $2 \le n$.
  - `Papers.arxiv_2408_06269.tendsto_ex2PMiss_div_sqrt`: proves the large-$n$ asymptotic
    `ex2PMiss n / √(log n / n) → 1`.

## Source & Attribution

- **Title**: *Testing the Isotropic Cauchy Hypothesis*
- **Author(s)**: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim Issa
- **Copyright**: Copyright © 2024 Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim Issa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.06269 (`arXiv:2408.06269v1`); DOI: https://doi.org/10.3390/e26121084; Entropy 2024, 26(12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

- **Verification**: Every declaration across all modules in `Papers.arxiv_2408_06269` is proved
  with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Source coverage**: All compiled mathematical definitions, constructions, lemmas, theorems, and
  appendices in `Arxiv.tex` (`arXiv:2408.06269v1`) are formalized
  on canonical shared carriers (`Mathlib`, `TauCeti`, and `PaperLib`), including:
  - Section 2 & Section 4.1–4.2: isotropic Gaussian and
    Cauchy laws on `EuclideanSpace ℝ (Fin n)`, scaling reduction $\xi = \sqrt{2}\sigma / \gamma$,
    radial likelihood ratio $\ell(r)$, Lambert $W_0$ / $W_{-1}$ level-set characterization, exact
    polar/incomplete-Gamma/Laplace integral formulas, and global continuity/monotonicity/threshold
    inversion.
  - Section 3 & Section 4.3: Lemma 1, Bayesian
    MAP risk optimality over all randomized tests, amended Theorem 1,
    Neyman–Pearson optimality (`IsMostPowerfulTest`), Lemma 2, and
    Theorem 2.
  - Appendix A: $D(p_C \| p_G) = \infty$ and
    $D(p_G \| p_C) \sim \frac{1}{2}\ln n$.
  - Appendix B: Examples 1–3 illustrating asymmetric error rates under
    correlated hypotheses (in Example 1, exact error probabilities `ex1PFalseAlarm_eq` and
    `ex1PMiss_eq` hold for all $n \ge 1$, while strict ML separation `ex1_ml_iff` and
    `ex1_bayes_risk_optimal` are stated for $n \ge 2$; at $n = 1$ both densities equal $1/2$).
  - Appendix C: lower bound on $1 - P_D$ and Regime `(R-i)` equivalence.
- **Repaired source discrepancies ([Formalization Notes](#formalization-notes))**: Three minor
  discrepancies in the source text are formally refuted under standard Lean axioms and amended:
  1. Theorem 1 (`Arxiv.tex:279`): `paperBayesConst` vs. `bayesScaleConst`
     (`not_forall_theorem1_paperBayesConst`, `not_forall_theorem1_pFalseAlarm_paperBayesConst`,
     `not_forall_theorem1_bayesError_paperBayesConst`, repaired in `theorem1_bayes_asymptotics`).
  2. Appendix B Example 2 (`Arxiv.tex:1404`): spurious $\sqrt{2/\pi}$ factor on $P_F$
     (`not_tendsto_ex2PFalseAlarm_div_paper`, repaired in `tendsto_ex2PFalseAlarm_div`).
  3. Appendix B Example 2 (`Arxiv.tex:1417`): exact $1 - P_D$ numerator count `2 * i₀(n) - n - 1`
     (`ex2PMiss_two_ne_paper`, repaired in `ex2PMiss_eq`).
- **Figures and informal remarks**: Section 3.1 (Figures 1–3: `fig1.eps`,
  `fig2.eps`, `fig3.eps`) presents numerical plot illustrations for $\xi = \sqrt{2}$, $n \in
  [11, 340]$ (the underlying theoretical formulas and rates are formalized; standalone numerical
  plotting code is outside the Lean development). Figure 4 (`plot_n5n8n13_big.png`) illustrates
  the unimodal ratio $\ell(r)$ formalized in `Setup.lean` and `RadialProfile.lean`. Section 5
  contains concluding commentary and speculative discussion alongside references to Appendix A and
  Theorem 2.

## Module Structure

| Module | Contents & Key Declarations |
|:--- |:--- |
| `Papers/arxiv-2408.06269.lean` | Root umbrella re-exporting all 17 paper modules |
| `Papers/arxiv-2408.06269/Setup.lean` | `xiParam`, `gaussianLaw`, `cauchyLaw`, `gaussianPDF`, `cauchyPDF`, `radialLikelihoodRatio`, `etaZero`, `rMax`, `etaMax`, `lrtAcceptGaussian`, `pFalseAlarm`, `pMiss`, `pDetect`, `bayesError` |
| `Papers/arxiv-2408.06269/RadialProfile.lean` | `argW`, `rootR1Sq`, `rootR2Sq`, `eta_le_radialLikelihoodRatio_iff`, monotonicity and limit properties |
| `Papers/arxiv-2408.06269/RadialIntegrals.lean` | `integral_radial_euclideanSpace`, `pMiss_eq_radial_integral`, `pMiss_eq_inv_sq_integral` |
| `Papers/arxiv-2408.06269/FalseAlarmIntegrals.lean` | `one_sub_pFalseAlarm_eq_radial_integral`, `pFalseAlarm_eq_regularizedUpperGamma`, `pFalseAlarm_eq_laplace_integral` |
| `Papers/arxiv-2408.06269/ThresholdInversion.lean` | `etaPeak`, `continuous_pFalseAlarm`, `continuous_pMiss`, `strictMonoOn_pFalseAlarm_Icc`, `strictAntiOn_pMiss_Icc`, `existsUnique_threshold_pFalseAlarm`, `existsUnique_threshold_pMiss` |
| `Papers/arxiv-2408.06269/Preliminaries.lean` | Stirling Gamma ratios, `tendsto_etaMax_div_sqrt`, `tendsto_etaMax_rpow`, `tendsto_etaZero_rpow_mul`, Lambert $W$ expansions, `invGaussianQ`, Mills' ratio tails |
| `Papers/arxiv-2408.06269/OperatingRegimes.lean` | `deltaN`, `rateFn`, `rate_eq_of_mem_eta`, root asymptotics across Regimes `(R-i)`, `(R-ii)`, `(R-iii)` |
| `Papers/arxiv-2408.06269/KLDivergence.lean` | `klDiv_cauchyLaw_gaussianLaw_eq_top`, `klDiv_gaussianLaw_cauchyLaw_ne_top`, `toReal_klDiv_gaussianLaw_cauchyLaw_eq` |
| `Papers/arxiv-2408.06269/KLDivergenceAsymp.lean` | `klIntegral_le_log`, `tendsto_klIntegral_div_log`, `tendsto_klDiv_gaussianLaw_cauchyLaw_div_half_log` |
| `Papers/arxiv-2408.06269/CorrelatedExamples.lean` | Appendix B Examples 1 and 3 (`ex1H0`, `ex1H1`, `ex1_ml_iff`, `ex1_bayes_risk_optimal`, `ex3H0`, `ex3H1`, `ex3_ml_iff`, `ex3_bayes_risk_optimal`, exact error probabilities) |
| `Papers/arxiv-2408.06269/BetaBinomialExample.lean` | Appendix B Example 2 finite-$n$ model (`ex2H0`, `ex2H1`, `ex2_ml_iff`, `ex2_bayes_risk_optimal`, `ex2ThresholdIdx`, `ex2PMiss_eq`, `ex2PMiss_two_ne_paper`, `ex2PFalseAlarm_eq`) |
| `Papers/arxiv-2408.06269/BetaBinomialAsymptotics.lean` | `tendsto_ex2ThresholdIdx_asymptotic`, `tendsto_ex2PMiss_div_sqrt`, `tendsto_ex2PFalseAlarm_div`, `not_tendsto_ex2PFalseAlarm_div_paper` |
| `Papers/arxiv-2408.06269/MissAsymptotics.lean` | `pMiss_ge_upperIncompleteGamma`, `tendsto_pMiss_div_upperIncompleteGamma_regime1`, `tendsto_pMiss_div_regime1`, `tendsto_pMiss_regime3`, `missRegime2Limit`, `existsUnique_kappa_of_mem_Ioo`, `tendsto_div_etaMax_rpow_of_pMiss_eq` |
| `Papers/arxiv-2408.06269/FalseAlarmAsymptotics.lean` | `rateFn` convexity/quadratic bounds, `sCoord`, improper tail integral bounds, `tendsto_gaussianQ_div_of_sq_sub` |
| `Papers/arxiv-2408.06269/FalseAlarmLimits.lean` | `tendsto_pFalseAlarm_div_regime1`, `exists_bounds_pFalseAlarm_regime2`, `tendsto_pFalseAlarm_regime2` |
| `Papers/arxiv-2408.06269/BayesianTheorem.lean` | `lemma1_asymptotics`, `tildeEta`, `bayesTestRisk`, `bayesTestRisk_lrt_le_of_isRandomizedTest`, `bayesScaleConst`, `theorem1_bayes_asymptotics`, `exists_bounds_bayesError_bayes`, `not_forall_theorem1_*_paperBayesConst` |
| `Papers/arxiv-2408.06269/NeymanPearsonTheorem.lean` | `isMostPowerfulTest_lrt`, `npThresholdFalseAlarm`, `npThresholdMiss`, `lemma2_regime_pFalseAlarm`, `lemma2_regime_pMiss`, `kappa0`, `theorem2_neymanPearson` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2408_06269'
lake exe axioms --module 'Papers.arxiv_2408_06269'
```
