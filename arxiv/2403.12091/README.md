# Formalization of `arXiv:2403.12091v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Deformation of power law in the double Pareto distribution using uniformly distributed observation time*
- **Authors**: Ken Yamamoto, Takashi Bando, Hirokazu Yanagawa, and Yoshihiro Yamazaki
- **Source**: `arXiv:2403.12091v2` (2024), DOI: `10.1088/1742-5468/ad3a5c`, *Journal of Statistical Mechanics: Theory and Experiment* 2024, 043405
- **Namespace**: `Papers.arxiv_2403_12091`
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

All citations below refer to the compiled source `manuscript.tex` (`arXiv:2403.12091v2`).

1. **Omitted $-1 / (\sigma_\ast^2 S_0^2)$ term in the $\tilde{\mu}_\ast = 0$ right-hand derivative $f_{\mathrm{uni}}'(S_0^+)$** (`manuscript.tex`, Subsection 2.1, displayed equation preceding Eq. (13), lines 299–305):
   - **Note**: For $\tilde{\mu}_\ast = 0$, the printed formula states
     $$f_{\mathrm{uni}}'(S_0^+) = -\frac{2}{\sqrt{2\pi}\,\sigma_\ast S_0^2}.$$
     However, for $x > S_0$, Eq. (11) gives
     $$f_{\mathrm{uni}}(x) = \frac{2}{\sqrt{2\pi}\,\sigma_\ast x}\exp\!\left(-\frac{(\ln(x/S_0))^2}{2\sigma_\ast^2}\right) - \frac{\ln(x/S_0)}{\sigma_\ast^2 x}\operatorname{erfc}\!\left(\frac{\ln(x/S_0)}{\sqrt{2}\sigma_\ast}\right),$$
     whose right-hand derivative at $x = S_0$ includes the derivative of $-\frac{\ln(x/S_0)}{\sigma_\ast^2 x}$ at $x = S_0$, namely $-\frac{1}{\sigma_\ast^2 S_0^2}$. Thus
     $$f_{\mathrm{uni}}'(S_0^+) = -\frac{1}{\sigma_\ast^2 S_0^2} - \frac{2}{\sqrt{2\pi}\,\sigma_\ast S_0^2},$$
     which also agrees with the $\tilde{\mu}_\ast \to 0$ limit of the $\tilde{\mu}_\ast \ne 0$ branch and matches the $+1 / (\sigma_\ast^2 S_0^2)$ term included in $f_{\mathrm{uni}}'(S_0^-)$ (Eq. (13), line 312).
   - **Counterexample and formalization**: For any $S_0 > 0$ and $\sigma_\ast > 0$, `Papers.arxiv_2403_12091.not_hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0_mutildeStar_zero_raw` proves that `uniformTimeGBMPDF s0 0 sigmaStar` does not have right-hand derivative `-(2 / (Real.sqrt (2 * Real.pi) * sigmaStar * s0 ^ 2))` at `s0`, and `Papers.arxiv_2403_12091.hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0_mutildeStar_zero` proves the exact right-hand derivative `-(1 / (sigmaStar ^ 2 * s0 ^ 2) + 2 / (Real.sqrt (2 * Real.pi) * sigmaStar * s0 ^ 2))` in [`Papers/arxiv_2403_12091/DensityAndShape.lean`](Papers/arxiv_2403_12091/DensityAndShape.lean).

2. **Missing $\ln(x/S_0)$ factor and $x < S_0$ signum term in the $\tilde{\mu}_\ast = 0$ CCDF formula** (`manuscript.tex`, Section 3, unnumbered displayed equation following Eq. (14), line 431):
   - **Note**: For $\tilde{\mu}_\ast = 0$, the unnumbered displayed equation following Eq. (14) is printed as
     $$F_{\mathrm{uni}}(x) = \frac{1}{2}\operatorname{erfc}\!\left(\frac{\ln(x/S_0)}{\sqrt{2}\sigma_\ast}\right) - \frac{1}{2\sqrt{2\pi}\sigma_\ast}\exp\!\left(-\frac{(\ln(x/S_0))^2}{2\sigma_\ast^2}\right) + \frac{1}{2\sigma_\ast^2}\left(\ln\frac{x}{S_0}\right)^2\operatorname{erfc}\!\left(\frac{\ln(x/S_0)}{\sqrt{2}\sigma_\ast}\right).$$
     Both integrating Eq. (11) over $(x, \infty)$ and taking the $\tilde{\mu}_\ast \to 0$ limit of Eq. (14) yield instead
     $$F_{\mathrm{uni}}(x) = \left(\frac{1}{2} + \frac{(\ln(x/S_0))^2}{2\sigma_\ast^2}\right)\operatorname{erfc}\!\left(\frac{\ln(x/S_0)}{\sqrt{2}\sigma_\ast}\right) - \frac{\ln(x/S_0)}{\sqrt{2\pi}\sigma_\ast}\exp\!\left(-\frac{(\ln(x/S_0))^2}{2\sigma_\ast^2}\right) - \frac{1 - \operatorname{sgn}(x - S_0)}{2}\frac{(\ln(x/S_0))^2}{\sigma_\ast^2},$$
     where the exponential term carries a factor of $2\ln(x/S_0)$ (so it vanishes at $x = S_0$, giving $F_{\mathrm{uni}}(S_0) = 1/2$) and the signum term accounts for the reflection of $|\ln(y/S_0)|$ on $(x, S_0)$ when $x < S_0$.
   - **Counterexample and formalization**: For any $S_0 > 0$ and $\sigma_\ast > 0$, `Papers.arxiv_2403_12091.uniformTimeGBMCCDF_mutildeStar_zero_ne_tailIntegral_at_s0` proves that the literal zero-drift CCDF expression differs from $\int_{S_0}^\infty f_{\mathrm{uni}}(y)\,\mathrm{d}y$ at $x = S_0$ by $1 / (2\sqrt{2\pi}\sigma_\ast) \ne 0$, while `Papers.arxiv_2403_12091.integral_Ioi_uniformTimeGBMPDF_mutildeStar_zero` and `Papers.arxiv_2403_12091.tendsto_uniformTimeGBMCCDF_mutildeStar_zero` establish both the exact tail integral and the $\tilde{\mu}_\ast \to 0$ limit for `uniformTimeGBMCCDFZeroDrift` in [`Papers/arxiv_2403_12091/CCDFAndMoments.lean`](Papers/arxiv_2403_12091/CCDFAndMoments.lean).

3. **Exponent $\sigma_\ast^2 + \mu_\ast$ in place of $\sigma_\ast^2 + 2\mu_\ast$ in the variance formula** (`manuscript.tex`, Section 4, lines 467 and 471–473):
   - **Note**: Substituting $k = 2$ and $\tilde{\mu}_\ast = \mu_\ast - \sigma_\ast^2 / 2$ into the Section 4 $k$-th moment formula gives
     $$\frac{k^2\sigma_\ast^2}{2} + k\tilde{\mu}_\ast = 2\sigma_\ast^2 + 2\left(\mu_\ast - \frac{\sigma_\ast^2}{2}\right) = \sigma_\ast^2 + 2\mu_\ast,$$
     so $E[S_T^2] = \frac{e^{\sigma_\ast^2 + 2\mu_\ast} - 1}{\sigma_\ast^2 + 2\mu_\ast} S_0^2$ (with removable-singularity limit $S_0^2$ at $\mu_\ast = -\sigma_\ast^2 / 2$). In lines 467 and 471–473, the second-moment term in $V[S_T] = E[S_T^2] - E[S_T]^2$ is written with $\sigma_\ast^2 + \mu_\ast$ (and the threshold condition as $\mu_\ast = -\sigma_\ast^2$) rather than $\sigma_\ast^2 + 2\mu_\ast$ (and $\mu_\ast = -\sigma_\ast^2 / 2$).
   - **Counterexample and formalization**: At $(S_0, \mu_\ast, \sigma_\ast) = (1, 1, 1)$, `Papers.arxiv_2403_12091.uniformTimeGBMVariance_ne_moment_two_sub_sq` proves that the literal variance formula differs from $E[S_T^2] - E[S_T]^2$, while `Papers.arxiv_2403_12091.uniformTimeGBMMoment_two_sub_sq_eq_varianceCorrected` and `Papers.arxiv_2403_12091.uniformTimeGBMMoment_two_sub_sq_eq_variance_of_muStar_zero` prove the exact formula `uniformTimeGBMVarianceCorrected` in [`Papers/arxiv_2403_12091/CCDFAndMoments.lean`](Papers/arxiv_2403_12091/CCDFAndMoments.lean).

## Source & Attribution

- **Title**: *Deformation of power law in the double Pareto distribution using uniformly distributed observation time*
- **Author(s)**: Ken Yamamoto, Takashi Bando, Hirokazu Yanagawa, Yoshihiro Yamazaki
- **Copyright**: Copyright © 2024 Ken Yamamoto, Takashi Bando, Hirokazu Yanagawa, Yoshihiro Yamazaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.12091 (`arXiv:2403.12091`); DOI: https://doi.org/10.1088/1742-5468/ad3a5c; Journal of Statistical Mechanics 2024, 043405 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Attribution and License

Adapted (AI-generated Lean 4 formalization) from: Ken Yamamoto, Takashi Bando, Hirokazu Yanagawa, Yoshihiro Yamazaki, "Deformation of power law in the double Pareto distribution using uniformly distributed observation time", arXiv:2403.12091 (v2), https://arxiv.org/abs/2403.12091, DOI: https://doi.org/10.1088/1742-5468/ad3a5c. Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.

## Scope

This formalization covers all mathematical definitions, derivations, asymptotic analyses, moment formulas, unimodality theorems, and discrete-time multiplicative process calculations in Sections 1–5 and Appendix A of `arXiv:2403.12091v2`, proven unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Background distributions and special integrals** (`PaperLib`):
  - Improper and definite integrals of $\exp(-a^2 u^2 - b^2/u^2)$ and $\exp(-b^2/u^2)$ (`PaperLib/Analysis/SpecialFunctions/GaussianReciprocalIntegral.lean`).
  - Lognormal PDF/CCDF/moments and the classical exponential-observation-time double Pareto distribution, normalization, and moment-existence threshold (`PaperLib/Probability/Distributions/DoublePareto.lean`).
- **Uniform-observation-time geometric Brownian motion** (`Papers/arxiv_2403_12091/`):
  - Dimensionless time-scaling reduction $u = \sqrt{t / T_{\max}}$ and closed-form PDF $f_{\mathrm{uni}}(x)$ for $\tilde{\mu}_\ast \ne 0$ and $\tilde{\mu}_\ast = 0$ (Section 2, Eqs. (7), (10)–(11)).
  - Continuity in $\tilde{\mu}_\ast$ and $x \in (0, \infty)$, strict positivity $f_{\mathrm{uni}}(x) > 0$, decay as $x \to 0^+$ and $x \to \infty$, and two-sided tail asymptotics $f_{\mathrm{uni}}(x) \sim \frac{2\sigma_\ast^2}{(\ln x)^2} f_{\mathrm{LN}}(x; \ln S_0 + \tilde{\mu}_\ast, \sigma_\ast^2)$ (Section 2).
  - Smoothness on $(0, \infty) \setminus \{S_0\}$, one-sided derivatives $f_{\mathrm{uni}}'(S_0^\pm)$, jump discontinuity $f_{\mathrm{uni}}'(S_0^-) - f_{\mathrm{uni}}'(S_0^+) = 2 / (\sigma_\ast^2 S_0^2)$, non-differentiability at $S_0$, negativity $f_{\mathrm{uni}}'(S_0^+) < 0$, zero-drift threshold $\sigma_\ast < \sqrt{\pi / 2}$, and asymptotic curve $\tilde{\mu}_\ast / \sigma_\ast^2 \to 1/2$ along $f_{\mathrm{uni}}'(S_0^-) = 0$ (Subsection 2.1, Eq. (13)).
  - Exact complementary cumulative distribution function $F_{\mathrm{uni}}(x) = \int_x^\infty f_{\mathrm{uni}}(y)\,\mathrm{d}y$, unit normalization $\int_0^\infty f_{\mathrm{uni}}(y)\,\mathrm{d}y = 1$, and zero-drift limit $\tilde{\mu}_\ast \to 0$ (Section 3, Eq. (14) and the unnumbered zero-drift CCDF equation).
  - Finiteness and closed-form evaluation of all moments $E[S_T^k]$ for $k \in \mathbb{N}$, mean $E[S_T]$, variance $V[S_T]$, and non-monotonicity criterion $E[S_T^k] < S_0^k$ when $k^2 \sigma_\ast^2 / 2 + k \tilde{\mu}_\ast < 0$ (Section 4, unnumbered moment equations).
  - Strict convexity of $Q(w) = \ln(e^{w^2}\operatorname{erfc}(w))$ via $q'(w) = -2e^{w^2}\operatorname{erfc}(w)\int_w^\infty \operatorname{erfc}(u)\,\mathrm{d}u < 0$ and $\lim_{w \to \infty} q(w) = 0$, critical-point equations away from $S_0$, and existence and uniqueness of the global mode $x_{\mathrm{mode}} \in (0, S_0]$ with $x_{\mathrm{mode}} = S_0 \iff f_{\mathrm{uni}}'(S_0^-) \ge 0$ (Appendix A, Eqs. (15)–(17)).
  - Discrete multiplicative process $X_n = M_n X_{n-1}$, exact log-mean and log-variance integrals for Uniform $[a, b]$ and Pareto $(\nu, m_0)$ multipliers, benchmark evaluations at $(a, b) = (1/2, 3/2)$ and $(\nu, m_0) = (3, 1)$, and discrete uniform observation time $n \sim \mathrm{Uniform}\{1, \dots, N\}$ lognormal mixtures (Section 5; empirical Monte Carlo histograms in Fig. 6 are numerical illustrations and are not formalized).

Three minor algebraic typos in `arXiv:2403.12091v2` were identified during formalization, disproved with explicit parameter witnesses, and replaced by their exact formulas; see `## Formalization Notes`.

## Module Map

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 2–4 & Appendix A (definitions) | [`Papers/arxiv_2403_12091/Defs.lean`](Papers/arxiv_2403_12091/Defs.lean) | `uniformTimeGBMUnscaledPDF`, `uniformTimeGBMScaledIntegralPDF`, `uniformTimeGBMPDF`, `uniformTimeGBMRightDerivAtS0`, `uniformTimeGBMLeftDerivAtS0`, `uniformTimeGBMCCDF`, `uniformTimeGBMMoment`, `uniformTimeGBMMean`, `uniformTimeGBMVariance`, `erfcExpSqLog`, `erfcExpSqLogDeriv`, `erfcExpSqAux`, `erfcExpSqLogSecondDeriv` |
| Section 2 & Subsection 2.1 | [`Papers/arxiv_2403_12091/DensityAndShape.lean`](Papers/arxiv_2403_12091/DensityAndShape.lean) | `uniformTimeGBMUnscaledPDF_eq_scaledIntegralPDF`, `uniformTimeGBMScaledIntegralPDF_eq_uniformTimeGBMPDF`, `continuousOn_uniformTimeGBMPDF_Ioi`, `uniformTimeGBMPDF_pos`, `tendsto_uniformTimeGBMPDF_div_asymp_atTop`, `tendsto_uniformTimeGBMPDF_div_asymp_nhdsGT_zero`, `hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0`, `hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0_mutildeStar_zero`, `hasDerivWithinAt_uniformTimeGBMPDF_Iio_s0`, `not_differentiableAt_uniformTimeGBMPDF_s0`, `uniformTimeGBMRightDerivAtS0_neg`, `uniformTimeGBMLeftDerivAtS0_mutildeStar_zero_pos_iff`, `tendsto_leftDerivAtS0_zero_curve_ratio` |
| Section 3 & Section 4 | [`Papers/arxiv_2403_12091/CCDFAndMoments.lean`](Papers/arxiv_2403_12091/CCDFAndMoments.lean) | `uniformTimeGBMPDF_eq_no_abs`, `integral_Ioi_erfc_log_div`, `integral_Ioi_rpow_mul_erfc_log_div`, `integral_Ioi_uniformTimeGBMPDF_eq_uniformTimeGBMCCDF`, `integral_Ioi_zero_uniformTimeGBMPDF`, `uniformTimeGBMCCDFZeroDrift`, `integral_Ioi_uniformTimeGBMPDF_mutildeStar_zero`, `tendsto_uniformTimeGBMCCDF_mutildeStar_zero`, `integral_Ioi_zero_pow_mul_uniformTimeGBMPDF`, `uniformTimeGBMMoment_one_eq_mean`, `uniformTimeGBMVarianceCorrected`, `uniformTimeGBMMoment_two_sub_sq_eq_varianceCorrected`, `uniformTimeGBMMoment_lt_pow` |
| Appendix A | [`Papers/arxiv_2403_12091/Unimodality.lean`](Papers/arxiv_2403_12091/Unimodality.lean) | `hasDerivAt_erfcExpSqLog`, `hasDerivAt_erfcExpSqLogDeriv`, `hasDerivAt_erfcExpSqAux`, `erfcExpSqAux_pos`, `erfcExpSqLogSecondDeriv_pos`, `strictConvexOn_erfcExpSqLog`, `deriv_uniformTimeGBMPDF_mutildeStar_zero_eq_zero_iff`, `deriv_uniformTimeGBMPDF_eq_zero_iff_Q_eq`, `existsUnique_mode_uniformTimeGBMPDF` |
| Section 5 | [`Papers/arxiv_2403_12091/DiscreteMultiplicative.lean`](Papers/arxiv_2403_12091/DiscreteMultiplicative.lean) | `multiplicativeProcess_eq_prod`, `log_multiplicativeProcess_eq_sum`, `integral_uniformMultiplier_log`, `integral_uniformMultiplier_log_sq`, `uniformMultiplier_half_three_halves_bounds`, `integral_Ioi_paretoMultiplier_log`, `integral_Ioi_paretoMultiplier_log_sq`, `integral_Ioi_zero_pow_mul_discreteUniformLogNormalPDF` |
| Umbrella export | [`Papers/arxiv_2403_12091.lean`](Papers/arxiv_2403_12091/) | Re-exports all modules above |
