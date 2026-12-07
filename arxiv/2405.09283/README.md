# Bounds and Approximations for the Distribution of a Sum of Lognormal Random Variables (`arXiv:2405.09283v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, bounds, asymptotic limits, integral representations, and closed-form approximations in Fredrik Berggren, *Bounds and Approximations for the Distribution of a Sum of Lognormal Random Variables* (`arXiv:2405.09283v1`, May 2024).

All definitions, lemmas, and theorems in `Papers/arxiv-2405.09283/` and `Papers/arxiv-2405.09283.lean` are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations and zero external `megatheorem` axioms or unproved conjecture hypotheses.

## Formalization Notes

All notes below pertain to `arXiv:2405.09283v1` (`Bounds_and_approximations_on_the_sum_of_lognormal_RVs.tex`). None of these typographical slips affect the paper's main CDF upper bound (Eq. (14)), its asymptotic tightness as $\delta \to \infty$, Mellin-domain convergence on $(-\infty, \infty)$, or the closed-form and large-$N$ CDF approximations.

---

### 1. Extraneous $\sigma^{-1}$ Factor in the Inline Definition of $Q(x)$ (Section II.B, line 145)

- **Source location**: `Bounds_and_approximations_on_the_sum_of_lognormal_RVs.tex`, Section II.B, line 145, immediately following Eq. (11).
- **Source statement**: After writing $F_{Y_i}(\gamma, \delta) = 1 - Q\!\left(\frac{\ln(\gamma - \delta) - \mu_i}{\sigma_i}\right)$ for $\gamma > \delta$, line 145 defines
  $$Q(x) = \frac{1}{\sqrt{2\pi}\sigma} \int_x^\infty e^{-y^2/2}\,dy.$$
- **Note**: Because the argument of $Q$ in Eq. (11) is already standardized by $\sigma_i$, $Q(x)$ must be the standard unit-variance Gaussian tail function $Q(x) = \frac{1}{\sqrt{2\pi}} \int_x^\infty e^{-y^2/2}\,dy$ (`ProbabilityTheory.gaussianQ`). Retaining the extra factor $\sigma^{-1}$ scales $Q(x)$ by $1/\sigma$, so for any $\sigma > 0$ with $\sigma \neq 1$, $1 - Q_{\text{line 145}}\!\left(\frac{\ln(\gamma - \delta) - \mu}{\sigma}\right)$ approaches $1 - \frac{1}{\sigma} \neq 0$ as $\gamma \to \delta^+$ and disagrees with the true shifted lognormal CDF at every $\gamma > \delta$.
- **Formalized resolution & counterexample (`ShiftedLogNormal.lean`)**:
  - Repaired CDF theorems use `ProbabilityTheory.gaussianQ`: `cdf_shiftedLogNormalMeasure_of_gt`, `cdf_shiftedLogNormalMeasure_of_gt_sq`, `cdf_shiftedLogNormalMeasure_eq`, `cdf_shiftedLogNormalMeasure_eq_sq`.
  - Counterexample witnesses on `paperErratumQ σ x := (√(2 * π) * σ)⁻¹ * ∫ u in Ioi x, exp (-u ^ 2 / 2)`:
    - `one_sub_paperErratumQ_ne_cdf`: refutes equality with `cdf (shiftedLogNormalMeasure μ (σ^2) δ) γ` for every $\sigma > 0$ with $\sigma \neq 1$ and every $\gamma > \delta$.
    - `not_tendsto_one_sub_paperErratumQ_nhdsWithin_delta` and `one_sub_paperErratumQ_two_at_median`: at $\sigma = 2$, right-hand limit at $\delta^+$ is $1/2 \neq 0$ and the median value at $\gamma = \delta + e^\mu$ is $3/4 \neq 1/2$.

---

### 2. Left-Hand Side Argument in the Rescaled Left-Tail Display (Section II.C, line 210, Eq. (26))

- **Source location**: `Bounds_and_approximations_on_the_sum_of_lognormal_RVs.tex`, Section II.C, line 210 (Eq. (26)).
- **Source statement**: Rewriting the right-hand side $1 - Q\!\left(\frac{N\ln(\gamma/N) - \bar{\mu}}{\bar{\sigma}}\right)$ of Eq. (25) (line 205, whose left-hand side in line 204 is $F_{Z_N}((\gamma/N + \delta)^N, \delta)$), line 210 writes
  $$F_{Z_N}(\gamma, \delta) \approx 1 - Q\!\left(\frac{\ln(\gamma) - \ln(N) - \bar{\mu}/N}{\bar{\sigma}/N}\right).$$
- **Note**: On the left-hand side of Eq. (26), the argument $(\gamma/N + \delta)^N$ from Eq. (14) and line 204 is abbreviated to $\gamma$. For $\delta > 0$ and small $\gamma \in (0, \delta^N]$, the unscaled CDF $F_{Z_N}(\gamma, \delta)$ is identically $0$ (`cdf_prodShiftedLogNormalMeasure_of_le`), whereas $F_{Z_N}((\gamma/N + \delta)^N, \delta)$ is the upper bound from Eq. (14) that approaches $F_{W_N}((\gamma/N)^N) = 1 - Q\!\left(\frac{\ln \gamma - \hat{\mu}}{\hat{\sigma}}\right)$ at small $\gamma$.
- **Formalized resolution & counterexample (`CdfBound.lean`)**:
  - `left_tail_q_arg_eq` proves the exact algebraic identity $\frac{N \ln(\gamma/N) - \bar{\mu}}{\bar{\sigma}} = \frac{\ln \gamma - \ln N - \bar{\mu}/N}{\bar{\sigma}/N}$ for $N > 0$ and $\gamma > 0$.
  - `cdf_prodLogNormalMeasure_pow_div_eq_cdf_leftTail`, `cdf_leftTailLogNormal_of_pos`, and `cdf_sumLogNormalMeasure_le_cdf_leftTail` establish that $1 - Q\!\left(\frac{\ln \gamma - \hat{\mu}}{\hat{\sigma}}\right)$ is the exact CDF of `logNormalMeasure (leftTailMean n m) (leftTailVar n v)` (the law of $N \cdot W_N^{1/N}$) and upper-bounds $F_{Z_N}((\gamma/N + \delta)^N, \delta)$ for all $\gamma \ge 0$ and $\delta \ge 0$.
  - Counterexample witnesses: `cdf_prodShiftedLogNormalMeasure_ne_leftTail_of_le_pow` proves strict inequality for all $0 < n$, $0 \le \delta$, and $\gamma \le \delta^n$ (in particular $0 < \gamma \le \delta^n$ when $\delta > 0$), and `cdf_prodShiftedLogNormalMeasure_two_one_ne_leftTail` exhibits the explicit positive witness $N = 2$, $\mu_i = 0$, $\sigma_i = 1$, $\delta = 1$, $\gamma = 1$.

---

### 3. Omitted $(2\sigma^2)^{-1}$ Factor in the Quadratic-Logarithmic Tail Exponents (Section II.D, lines 229–239, Eqs. (31)–(33))

- **Source location**: `Bounds_and_approximations_on_the_sum_of_lognormal_RVs.tex`, Section II.D, lines 229–239 (Eqs. (31)–(33), between Eq. (30) and Eq. (34)).
- **Source statement**: Inspecting the endpoint decay of $f_Y(y, \delta) = \frac{1}{\sqrt{2\pi}\sigma(y-\delta)} e^{-\frac{(\ln(y-\delta)-\mu)^2}{2\sigma^2}}$ to determine the fundamental strip of $\phi_Y(s)$, lines 230, 234, and 238 (Eqs. (31)–(33)) write $f_Y(y, \delta) = \mathcal{O}((y - \delta)^{-\ln(y - \delta)})$ as $y \to \delta^+$ and $f_Y(y, \delta) = \mathcal{O}(y^{-\ln y})$ as $y \to \infty$.
- **Note**: Since $\exp\!\left(-\frac{(\ln u)^2}{2\sigma^2}\right) = u^{-\frac{\ln u}{2\sigma^2}}$, the quadratic-logarithmic exponent carries a factor of $\frac{1}{2\sigma^2}$. Whenever $2\sigma^2 > 1$ (for instance $\mu = 0, \sigma = 1$, which is plotted in Fig. 1 on line 251), $\frac{1}{2\sigma^2} < 1$, so $(y - \delta)^{\ln(y - \delta)} f_Y(y, \delta) \to +\infty$ as $y \to \delta^+$ and $y^{\ln y} f_Y(y, \delta) \to +\infty$ as $y \to \infty$, violating the literal unscaled $\mathcal{O}$-bounds. Because $\frac{\ln u}{2\sigma^2} \to \pm\infty$ for every $\sigma > 0$, $f_Y(y, \delta)$ still decays faster than every fixed power at both endpoints, so the paper's conclusion that the fundamental strip is $(-\infty, \infty)$ remains completely valid.
- **Formalized resolution & counterexample (`MellinConvolution.lean`)**:
  - `shiftedLogNormalPDFReal_eq_rpow_quadratic_log` gives the exact base-$(y - \delta)$ exponent $-1 + \frac{\mu}{\sigma^2} - \frac{\ln(y - \delta)}{2\sigma^2}$.
  - `shiftedLogNormalPDFReal_isBigO_sub_rpow_neg_mul_log_nhdsGT` and `shiftedLogNormalPDFReal_isBigO_rpow_neg_mul_log_atTop` prove the repaired quadratic-logarithmic $\mathcal{O}$-bounds for every $c < \frac{1}{2\sigma^2}$, and `shiftedLogNormalPDFReal_isBigO_sub_rpow_nhdsGT`, `shiftedLogNormalPDFReal_isBigO_rpow_atTop`, and `mellinDomain_shiftedLogNormalPDFReal_eq_univ` establish super-polynomial decay and the $(-\infty, \infty)$ fundamental strip.
  - `not_shiftedLogNormalPDFReal_isBigO_sub_rpow_neg_log_nhdsGT` and `not_shiftedLogNormalPDFReal_isBigO_rpow_neg_log_atTop` refute both literal unscaled bounds at $\mu = 0, \sigma = 1$ (`v = 1`) for every $\delta \ge 0$.

---

### 4. Asymptotic Remainder Order $\mathcal{O}(\delta^{-2})$ vs. $\mathcal{O}(\delta^{-1})$ in the Appendix (line 494, Eq. (67))

- **Source location**: `Bounds_and_approximations_on_the_sum_of_lognormal_RVs.tex`, Appendix, line 494 (Eq. (67)).
- **Source statement**: Expanding $\delta \prod_{i=1}^N \left(1 + \frac{y_i}{N\delta} + \mathcal{O}(\delta^{-2})\right) - \delta$, line 494 writes
  $$\lim_{\delta \to \infty} \left(\frac{y_1 + y_2 + \dots + y_N}{N} + \mathcal{O}\!\left(\frac{1}{\delta^2}\right)\right).$$
- **Note**: Multiplying the product expansion $1 + \frac{1}{N\delta}\sum_{i=1}^N y_i - \frac{1}{2N\delta^2}\sum_{i=1}^N (y_i - \mathrm{AM}(\mathbf{y}))^2 + \mathcal{O}(\delta^{-3})$ by $\delta$ produces a leading error of order $\delta \cdot \mathcal{O}(\delta^{-2}) = \mathcal{O}(\delta^{-1})$ whenever the entries $y_i$ are not all equal; only when $y_1 = \dots = y_N$ does the $\delta^{-1}$ variance coefficient vanish. Since $\mathcal{O}(\delta^{-1}) \to 0$ as $\delta \to \infty$, the target limit $\lim_{\delta \to \infty} \mathrm{TM}(\mathbf{y}, \delta) = \mathrm{AM}(\mathbf{y})$ (line 127 and line 495) holds unchanged.
- **Formalized resolution & counterexample (`TangentialMeanAsymptotics.lean`)**:
  - `tangentialMean_sub_arithMean_asymptotics` proves the exact second-order expansion $\mathrm{TM}(\mathbf{y}, \delta) - \mathrm{AM}(\mathbf{y}) = -\frac{1}{2N}\sum_{i=1}^N (y_i - \mathrm{AM}(\mathbf{y}))^2\,\delta^{-1} + \mathcal{O}(\delta^{-2})$, `tangentialMean_sub_arithMean_isBigO_inv` proves the $\mathcal{O}(\delta^{-1})$ bound, and `tendsto_tangentialMean_atTop` proves the $\delta \to \infty$ limit.
  - `tangentialMean_sub_arithMean_isBigO_inv_sq_iff` proves that $\mathrm{TM}(\mathbf{y}, \delta) - \mathrm{AM}(\mathbf{y}) = \mathcal{O}(\delta^{-2})$ if and only if all $y_i$ coincide, and `not_tangentialMean_sub_arithMean_isBigO_inv_sq` refutes the $\mathcal{O}(\delta^{-2})$ bound on the positive-integer vector $\mathbf{y} = (1, 2)$.

## Source & Attribution

- **Title**: *Bounds and Approximations for the Distribution of a Sum of Lognormal Random Variables*
- **Author(s)**: Fredrik Berggren
- **Copyright**: Copyright © 2024 Fredrik Berggren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09283 (`arXiv:2405.09283v1`); arXiv eess.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Architecture

Every declaration lives inside `namespace Papers.arxiv_2405_09283` and is stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MeasureTheory.Measure`, `ProbabilityTheory.gaussianReal`, `TauCeti.Probability.logNormalMeasure`, `ProbabilityTheory.cdf`, `ProbabilityTheory.gaussianQ`, `mellin`, `mellinInv`, `MeasureTheory.mellinMulConv`, `ProbabilityTheory.IsLindebergArray`, `Polynomial.physicistsHermiteR`, and `Polynomial.hermiteZero`). Numerical Monte-Carlo curves and empirical figure plots in Section IV are outside mathematical theorem scope, while all analytical formulas, inequalities, monotonicity properties, and asymptotic behaviors referenced in Section IV (including Farley's CCDF lower bound, monotonicity of the inflection gap $\epsilon = \ln\gamma - x_0$, dominance of the recursive approximations over Farley's bound, fixed-$\gamma$ large-$N$ behavior, and fixed-$N$ large-$\delta$ behavior of the normal approximation) are formalized.

| Module | Paper Sections | Key Results |
|:--- |:--- |:--- |
| `TangentialMean.lean` | §II.A (Footnote 1, Eqs. 5–8), §II.C (Eqs. 19–22) | Weighted and unweighted arithmetic, geometric, and tangential means; $\mathrm{GM} \le \mathrm{TM} \le \mathrm{AM}$ (`geomMean_le_tangentialMean_le_arithMean`) with exact equality characterizations (`geomMean_eq_tangentialMean_iff`, `tangentialMean_eq_arithMean_iff`); Sándor's monotonicity and strict monotonicity in $\delta$ (`tangentialMean_monoOn`, `tangentialMean_strictMonoOn`); min–max bounds and spread squeeze limits. |
| `TangentialMeanAsymptotics.lean` | §II.A (Eq. 9), Appendix (Eqs. 64–68) | Algebraic factoring of $(\prod_{i=1}^N (\delta + y_i))^{1/N}$; second-order Taylor expansion of $(1 + t)^{1/N}$; exact variance-governed large-$\delta$ expansion $\mathrm{TM}(\mathbf{y}, \delta) = \mathrm{AM}(\mathbf{y}) - \frac{1}{2N}\sum_i (y_i - \mathrm{AM}(\mathbf{y}))^2 \delta^{-1} + \mathcal{O}(\delta^{-2})$ (`tangentialMean_sub_arithMean_asymptotics`); $\lim_{\delta \to \infty} \mathrm{TM}(\mathbf{y}, \delta) = \mathrm{AM}(\mathbf{y})$ (`tendsto_tangentialMean_atTop`); characterization and counterexample for the $\mathcal{O}(\delta^{-2})$ remainder note. |
| `ShiftedLogNormal.lean` | §II.B (Eqs. 10–11, line 145) | Univariate shifted lognormal law `shiftedLogNormalMeasure` ($Y_i = \delta + e^{X_i}$), Lebesgue PDF `shiftedLogNormalPDFReal`, `gaussianQ` CDF representation (`cdf_shiftedLogNormalMeasure_eq_sq`), expectation, variance, decibel-to-Neper conversion $\lambda = \ln(10)/10$ (`dbScale`), and line-145 $Q$-normalization counterexamples. |
| `ShiftedLogNormalProduct.lean` | §II.B (Eqs. 12–13), §II.C (Eq. 23) | Product $Z_N = \prod_{i=1}^N (\delta + e^{X_i})$ (`prodShiftedLogNormal`) and its independent law `prodShiftedLogNormalMeasure`; support bound $Z_N > \delta^N$ and CDF integral formula; closed-form $Q$-function CDF of the unshifted product $W_N = \prod_{i=1}^N e^{X_i}$ for independent, jointly Gaussian (`HasGaussianLaw`), and `multivariateGaussian` families. |
| `CdfBound.lean` | §II.A (Eqs. 2–4), §II.B (Eq. 14), §II.C (Eqs. 15–17, 24–28) | Lognormal sum $S_N = \sum_{i=1}^N e^{X_i}$ (`sumLogNormal`), atomlessness of `sumLogNormalMeasure`, and SIR outage probability identities; main upper bound $F_{S_N}(\gamma) \le F_{Z_N}((\gamma/N + \delta)^N, \delta)$ (`cdf_map_sumLogNormal_le_cdf_map_prodShiftedLogNormal`) without any independence assumption; antitonicity in $\delta$ and dominance over the geometric-mean bound; unconditional convergence $\lim_{\delta \to \infty} F_{Z_N}((\gamma/N + \delta)^N, \delta) = F_{S_N}(\gamma)$ (`tendsto_cdf_map_prodShiftedLogNormal_atTop`); rescaled density change of variables; left-tail $\gamma \to 0^+$ limit, rescaled lognormal parameters $(\hat{\mu}, \hat{\sigma}^2)$, and Eq. (26) counterexamples. |
| `MellinConvolution.lean` | §II.D (Eqs. 29–34) | Recursive multiplicative (Mellin) convolution density `prodShiftedLogNormalPDFReal` and finite-range integral reduction on $(\delta^{n-1}, x/\delta]$; Lebesgue density bridge `prodShiftedLogNormalMeasure_eq_withDensity`; Mellin transform `shiftedLogNormalMellin`, super-polynomial endpoint decay and Eqs. (31)–(33) counterexamples, fundamental strip $(-\infty, \infty)$ (`mellinDomain_shiftedLogNormalPDFReal_eq_univ`), Mellin product rule, vertical integrability, and pointwise Mellin inversion (`mellinInv_prod_shiftedLogNormalMellin_eq`, `tendsto_verticalIntegral_shiftedLogNormalMellin_pow_eq`). |
| `RescaledDensityLimit.lean` | §II.A (line 107), §II.C (Eqs. 16–18) | Concrete additive-convolution sum density `sumLogNormalPDFReal` (`sumLogNormalMeasure_eq_withDensity`, `continuous_sumLogNormalPDFReal`, `cdf_map_sumLogNormal_eq_integral_pdf`); concrete rescaled shifted-product density integrals and derivative `hasDerivAt_cdf_prodShiftedLogNormalMeasure_comp`; unconditional compact-uniform and pointwise convergence of $(x/N + \delta)^{N-1} f_{Z_N}((x/N + \delta)^N, \delta)$ to $f_{S_N}(x)$ as $\delta \to \infty$ (`tendstoUniformlyOn_rescaledProdDensity_prodShiftedLogNormalPDFReal`, `tendsto_rescaledProdDensity_prodShiftedLogNormalPDFReal_atTop`). |
| `RecursiveApproximation.lean` | §III.A (Eqs. 35–48), §III.B (Eqs. 49–55), §IV.C | Exact $N = 2$ and $S_{n+1}$ convolution integrals and $\delta \to \infty$ reduction; truncated Gaussian normalization $C_2(\gamma)$, density $h_2(x)$, mean $\mu_2(\gamma)$, and unconditional Mills'-ratio bound $e^{\mu_2(\gamma)} < \gamma$ (`exp_truncGaussianMean_lt`); closed-form $N = 2$ and general-$N$ recursive approximations (`approxCdfTwo`, `approxCdfThree`, `recursiveApproxCdf`); first and second derivatives of $g(x)$, unique inflection point $x_0 < \ln \gamma$ (`existsUnique_inflectionPoint`), concavity on $(-\infty, x_0]$, conditional Jensen inequality, strict decrease of $\epsilon = \ln \gamma - x_0$ in $\gamma$ and $\sigma$, and strict dominance over Farley's CCDF lower bound for $N \ge 2$. |
| `LargeSampleApproximation.lean` | §III.C (Eqs. 56–62), §IV.B (Eq. 63), §IV.C | Geometric-mean shifted lognormal variable $\tilde{Z}_N = Z_N^{1/N}$; $L^p$ integrability and positivity of variance of $\ln(\delta + e^X)$; Lindeberg–Lévy CLT for $\ln \tilde{Z}_N$ (`tendsto_cdf_standardized_log_geomShiftedLogNormal`), CLT-scale consistency with `largeNCdfApprox`, and fixed-$\gamma, N \to \infty$ left-tail convergence; fixed-$N, \delta \to \infty$ asymptotics (`tendsto_mul_tildeMu_sub_log_atTop`, `tendsto_sq_mul_tildeVarUnit_atTop`, `tendsto_largeNCdfApprox_atTop_delta`), non-convergence to the sum CDF/CCDF, and CCDF non-lower-bound witnesses; Gauss–Hermite quadrature exactness up to degree $2M - 1$ (`gaussHermite_exact_of_natDegree_lt`); Farley's CCDF lower bound (`farley_ccdf_lower_bound_indep`, `farley_ccdf_lower_bound_iid`). |

See `## Formalization Notes` for minor typographical and statement notes encountered during formalization along with their verified Lean repairs and counterexample witnesses.
