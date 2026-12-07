# Formalization of `arXiv:2407.16401`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Some remarks on regularized Shannon sampling formulas* (`arXiv:2407.16401v2`, DOI `10.1007/s10543-025-01081-w`) by Melanie Kircheis, Daniel Potts, and Manfred Tasche.

## Formalization Notes

Source paper: Melanie Kircheis, Daniel Potts, and Manfred Tasche, *Some remarks on regularized Shannon sampling formulas*, `arXiv:2407.16401v2` (DOI: `10.1007/s10543-025-01081-w`, *BIT Numerical Mathematics*, 2025).

### 1. Omitted Aliasing Term in Theorem 2.1 and Equation (2.7) (`arxiv.tex:230-350`)

- **Source location**: `arxiv.tex`, Section 2, Theorem 2.1 (lines 230–245) and proof step (ii), especially equation (2.7) (lines 285–350, `arxiv.tex:318`).
- **Note**: In equation (2.7), the identity
  $$\hat f(\omega) = \frac{1}{\sqrt{2\pi}} \left(\sum_{k\in\mathbb Z} f(k)\,\mathrm{e}^{-\mathrm{i}k\omega}\right) \mathbf{1}_{[-\delta,\delta]}(\omega)$$
  truncates the $2\pi$-periodic Fourier series $\sum_{k\in\mathbb Z} f(k)\,\mathrm{e}^{-\mathrm{i}k\omega}$ outside $[-\delta,\delta]$, whereas the Fourier transform of the windowed sampling series $\sum_{k\in\mathbb Z} f(k)\,\mathrm{sinc}(t-k)\,\varphi(t-k)$ equals
  $$\frac{1}{2\pi}\left(\sum_{k\in\mathbb Z} f(k)\,\mathrm{e}^{-\mathrm{i}k\omega}\right)\int_{\omega-\pi}^{\omega+\pi} \hat\varphi(\tau)\,\mathrm{d}\tau$$
  on **all** of $\mathbb R$, including the $2\pi n$-shifted aliasing bands $\omega \in [-\delta + 2\pi n, \delta + 2\pi n]$ for $n \in \mathbb Z \setminus \{0\}$. Omitting these aliasing terms leaves out the contribution $\sum_{n \neq 0} |c_n(\omega)|$, where
  $$c_n(\omega) = \frac{1}{\sqrt{2\pi}} \int_{\omega + 2\pi n - \pi}^{\omega + 2\pi n + \pi} \hat\varphi(\tau)\,\mathrm{d}\tau.$$
  Consequently, the literal bound $\|f - R_{\varphi,m}f\|_{C_0(\mathbb R)} \le (E_1(m) + E_2(m)) \|f\|_{L^2(\mathbb R)}$ does not hold for all admissible window functions satisfying the stated hypotheses of Theorem 2.1.
- **Formal counterexample (under standard Lean axioms)**: In `Papers/arxiv_2407_16401/Counterexample.lean`, `Papers.arxiv_2407_16401.not_theorem_approxerror` and `Papers.arxiv_2407_16401.not_theorem_approxerror_L2` refute the literal universal bound using $\delta = 3\pi/4$, $m = 2$, the compactly supported tent window `tentWindow` ($t \mapsto \max(0, 1 - 2|t|)$), and $f = \mathrm{sincShift}\,(3\pi/4)\,(1/2)$ ($\|f\|_{L^2} = 1$). For this data, $E_2(2) = 0$ and $E_1(3\pi/4) \le 1 - 2/\pi^2 < 4/5$, whereas $(R_{\varphi,2} f)(1/2) = 0$ and $|f(1/2)| = \sqrt{3}/2 > 4/5$.
- **Adjusted formulation and preservation of downstream results**: `Papers/arxiv_2407_16401/ApproxError.lean` establishes the exact Poisson-summation error identity (`regError_eq_fourier_sum`), proves the amended bound (`approxerror_repaired`) with the aliasing constant `errorConstE1Alias` ($\max_{|\omega|\le\delta}\sum_{n\neq 0} |c_n(\omega)|$), shows that `errorConstE1Alias φ δ = errorConstE1 φ δ` whenever $\hat\varphi \ge 0$ (`approxerror_repaired_nonneg_fourier`), and provides the pointwise-envelope bound `approxerror_repaired_of_bound_le` that yields the exact downstream bounds of Sections 3–5 (Theorem 3.1, Remark 3.5 / equation (3.7), Theorem 4.2, and Theorem 5.3).

### 2. Minor Typographical Notes in Compiled Text (No Theorem Impact)

- **Section 2 step (iv) (`arxiv.tex:395`)**: The display equation prints $(R_{\varphi,m}f)(t)(t+n)$ where $(R_{\varphi,m}f)(t+n)$ is intended; the formalization uses `regShannon φ m f (t + n)`.
- **Section 3 Example 3.4 (`arxiv.tex:558` vs. `579`)**: The prose text at line 558 prints $\sigma = \alpha \cdot \frac{m}{\pi - \delta}$, whereas the figure caption at line 579 and equation (3.4) use the variance $\sigma^2 \in \{\frac{m}{4(\pi-\delta)}, \frac{m}{\pi-\delta}, \frac{4m}{\pi-\delta}\}$.
- **Section 5 Theorem 5.3 intermediate display (`arxiv.tex:1038`)**: In the display bounding $|\Delta_{\mathrm{cKB},2}(\omega)|$, the factor $\frac{1}{\pi}$ is omitted in front of $\frac{\beta}{I_0(\beta)-1}$; it is present in the preceding definition (5.11) (line 1015) and the resulting estimate at line 1050 ($\frac{4\beta}{\pi(I_0(\beta)-1)}$).

## Source & Attribution

- **Title**: *Some remarks on regularized Shannon sampling formulas*
- **Author(s)**: Melanie Kircheis, Daniel Potts, Manfred Tasche
- **Copyright**: Copyright © 2025 Melanie Kircheis, Daniel Potts, Manfred Tasche (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.16401 (`arXiv:2407.16401v2`, revised September 2025; originally posted July 2024); DOI: https://doi.org/10.1007/s10543-025-01081-w; *BIT Numerical Mathematics* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, counterexamples, amended theorems, and Sections 1–6 bounds in `Papers.arxiv_2407_16401` are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or conjecture axioms.

- **Section 2 repaired formalization note**: The literal unmodified statement of Theorem 2.1 omits the $2\pi$-periodic aliasing sum (`errorConstE1Alias`) due to truncating the periodic Fourier expansion of $\hat f$ outside $[-\delta, \delta]$ in equation (2.7). `Counterexample.lean` proves explicit standard-Lean-axiom refutations (`not_theorem_approxerror`, `not_theorem_approxerror_L2`), while `ApproxError.lean` proves the exact Poisson-summation representation and sharp amended estimates (`approxerror_repaired`, `approxerror_repaired_nonneg_fourier`, `approxerror_repaired_of_bound_le`), from which all Sections 3–6 bounds follow literally. See [Formalization Notes](#formalization-notes).
- **Open conjectures**: Conjectures 3.3, 4.3, and 5.4 (optimality of the chosen variance/shape parameters for the maximum exponential decay rate) are formalized as `Prop` definitions (`OptGaussVarianceConjecture`, `OptSinhShapeConjecture`, `OptCKBShapeConjecture`), while the corresponding achievable decay rates are proved unconditionally under standard Lean axioms.
- **Numerical illustrations (`pics/*.pdf`)**: The compiled figures in `pics/` are empirical evaluation plots of the localized $m$-truncation error on $[-1, 1]$ at $10^5$ points for the two-sinc test function (3.6). All analytical statements surrounding these examples (`testFunction`, `norm_toLp_testFunction`, localized error bounds on $[-1, 1]$, and the Section 6 decay-rate comparisons) are formalized in Lean.

## Module Inventory

- `Papers/arxiv_2407_16401.lean` — Root module re-exporting all paper modules.
- `Papers/arxiv_2407_16401/Defs.lean` — Section 1 definitions (`IsWindowFunction`, `regShannon`, `approxErrorC0`, `gaussWindow`, `modGaussWindow`, `cKBWindow`, `errorConstE1`, `errorConstE1Alias`, `errorConstE2`, `IsWindowFunction` instances).
- `Papers/arxiv_2407_16401/BandLimitedSinc.lean` — Dilated sinc-pair / shifted-sinc carriers (`sincPair`, `sincShift`) and the normalized two-sinc test function (`testFunction`, `norm_toLp_testFunction`).
- `Papers/arxiv_2407_16401/TruncError.lean` — Section 2 integer-sample Parseval identity (`hasSum_norm_sq_samples_int`), windowed series summability, and uniform truncation bound (`truncError_norm_le_E2`).
- `Papers/arxiv_2407_16401/Counterexample.lean` — `tentWindow` counterexample (`not_theorem_approxerror`, `not_theorem_approxerror_L2`).
- `Papers/arxiv_2407_16401/ApproxError.lean` — Poisson summation identity (`poisson_sincPi_mul_window`), exact error representation (`regError_eq_fourier_sum`), repaired Section 2 estimates (`approxerror_repaired`, `approxerror_repaired_nonneg_fourier`), and `nonvacuity_standing_hypotheses`.
- `Papers/arxiv_2407_16401/GaussianWindow.lean` — Section 3 Gaussian and modified Gaussian Fourier transforms, `errorConstE1_gaussWindow_le`, `errorConstE2_gaussWindow_le`, `approxerrorGauss`, `IsWeaklyOptimalGaussVariance`, `OptGaussVarianceConjecture`, `gauss_testFunction_error_le`, `modGauss_error_le`, and `gauss_strictly_better_than_modGauss`.
- `Papers/arxiv_2407_16401/BesselJ1Bounds.lean` — Section 4 Liouville ODE energy bound on $J_1$ (`abs_besselJ_one_le_inv_sqrt`), `estimate_integralJ1`, `estimate_integralJ1_of_one_le`, `integral_abs_besselJ_one_div_sqrt_sharp_le`, `bochnerFourier_sinhWindow_eq_besselJReduced`, `bochnerFourier_sinhWindow_inner`, and `integral_besselI_one_div_sqrt_one_sub_sq`.
- `Papers/arxiv_2407_16401/SinhWindowError.lean` — Section 4 $\sinh$-type Fourier decomposition, aliasing bound (`sinhWindow_aliasing_sum_le`), `approxerrorsinh` (Theorem 4.2), `OptSinhShapeConjecture`, `sinh_testFunction_error_le`, and `nonvacuity_approxerrorsinh`.
- `Papers/arxiv_2407_16401/CKBLemmas.lean` — Section 5 $I_0 - \mathbf{L}_0$ representation (`besselI_zero_sub_modStruveL_zero_eq`), sine-integral extrema (`sineIntegral_bounds_of_pi_le`), `abs_besselI_sub_modStruveL_le` (Lemma 5.1), `strictAntiOn_cKB_ratio` (Lemma 5.2), `exp_div_mul_besselI_zero_sub_one_lt`, and Potts–Tasche `sinc`-difference bound (`abs_sinc_sqrt_sq_sub_one_sub_sinc_le`).
- `Papers/arxiv_2407_16401/CKBWindowError.lean` — Section 5–6 `bochnerFourier_cKBWindow`, `abs_deltaCKB1_le`, 4-interval tail bound (`integral_Ioi_abs_sinc_sqrt_sq_sub_one_sub_sinc_lt_one`), `cKBWindow_aliasing_sum_le`, `approxerrorcKB` (Theorem 5.3), `OptCKBShapeConjecture`, `cKB_testFunction_error_le`, Section 6 comparisons (`sinh_bound_lt_cKB_bound`, `sinh_and_cKB_twice_gauss_decay_rate`, `tendsto_cKB_bound_div_gauss_bound_atTop`), and `nonvacuity_approxerrorcKB`.

## Source Correspondence

| Source result (`arxiv.tex`) | Formal declaration(s) | Status |
|:--- |:--- |:--- |
| §1 Equations (1.4)–(1.9), Remark 1.1 | `IsWindowFunction`, `regShannon`, `regShannon_intCast`, `regShannon_eq_sum_Ioo`, `approxErrorC0`, `gaussWindow`, `Real.sinhWindow`, `cKBWindow` | Formalized |
| §2 Theorem 2.1, Equations (2.1), (2.2), (2.7) | `not_theorem_approxerror`, `not_theorem_approxerror_L2`, `truncError_norm_le_E2`, `regError_eq_fourier_sum`, `approxerror_repaired`, `approxerror_repaired_nonneg_fourier` | Counterexample (literal) & repaired |
| §3 Theorem 3.1, Equations (3.1)–(3.3) | `errorConstE1_gaussWindow_le`, `errorConstE2_gaussWindow_le`, `approxerrorGauss`, `approxerrorGauss_sqrt` | Formalized |
| §3 Remark 3.2, Conjecture 3.3 | `IsWeaklyOptimalGaussVariance`, `isWeaklyOptimalGaussVariance_opt`, `OptGaussVarianceConjecture`, `approxerrorGauss_decay_rate` | Formalized (`Prop` + rate) |
| §3 Example 3.4, Equations (3.5)–(3.6) | `testFunction`, `isBandLimited_testFunction`, `norm_toLp_testFunction`, `gauss_testFunction_error_le`, `gauss_testFunction_Icc_error_le` | Formalized |
| §3 Remark 3.5, Equation (3.7) | `modGaussWindow`, `bochnerFourier_modGaussWindow`, `errorConstE1_modGaussWindow_le`, `modGauss_error_le`, `gauss_strictly_better_than_modGauss` | Formalized |
| §4 Lemma 4.1 | `estimate_integralJ1`, `estimate_integralJ1_of_one_le`, `abs_besselJ_one_le_inv_sqrt`, `integral_abs_besselJ_one_div_sqrt_sharp_le` | Formalized |
| §4 Theorem 4.2 (Equation (4.6)), Conjecture 4.3, Example 4.4 | `sinhWindow_inner_bound`, `sinhWindow_aliasing_sum_le`, `approxerrorsinh`, `OptSinhShapeConjecture`, `approxerrorsinh_decay_rate`, `sinh_testFunction_error_le` | Formalized |
| §5 Lemma 5.1, Lemma 5.2 | `abs_besselI_sub_modStruveL_le`, `strictAntiOn_cKB_ratio`, `exp_div_mul_besselI_zero_sub_one_lt` | Formalized |
| §5 Theorem 5.3 (Equation (5.7)), Conjecture 5.4, Example 5.5 | `bochnerFourier_cKBWindow`, `abs_deltaCKB1_le`, `integral_Ioi_abs_sinc_sqrt_sq_sub_one_sub_sinc_lt_one`, `approxerrorcKB`, `OptCKBShapeConjecture`, `cKB_testFunction_error_le` | Formalized |
| §6 Comparisons | `sinh_const_lt_cKB_const`, `sinh_bound_lt_cKB_bound`, `sinh_and_cKB_twice_gauss_decay_rate`, `tendsto_cKB_bound_div_gauss_bound_atTop` | Formalized |
