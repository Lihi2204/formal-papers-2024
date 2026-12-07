# Formalization of arXiv:2412.15648

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Kaoru Yoneda and Tsuyoshi Yoneda, *A sufficient condition for local limit theorem* (`arXiv:2412.15648v1`, dated 2024-12-20; source file `main.tex`).

## Formalization Notes

All line numbers below refer to `main.tex` (`arXiv:2412.15648v1`, dated 2024-12-20). Formal counterexamples and amended statements are compiled under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [Errata.lean](Papers/arxiv_2412_15648/Errata.lean), [FourierBounds.lean](Papers/arxiv_2412_15648/FourierBounds.lean), and [LocalLimit.lean](Papers/arxiv_2412_15648/LocalLimit.lean).

### 1. Main Theorem: Missing `1 / (2π)` Normalization and Scale Factor `σ`

- **Source location**: `main.tex`, Theorem 1 (lines 382–390).
- **Statement in source**:
  $$\lim_{N \to \infty} \Phi_N(x) = \sqrt{\frac{2\pi}{\gamma}} \exp\left(-\frac{x^2}{2\gamma}\right) \quad \text{uniformly.}$$
- **Note**: With $h_N = \sqrt{\sigma/N}$ ($\sigma \in \mathbb{Z}_{\ge 1}$), the $N$-fold convolution $\Phi_N$ is the density of $h_N \sum_{j=1}^N X_j$, which has variance $N h_N^2 \gamma = \sigma \gamma$. Fourier inversion therefore introduces the prefactor $(2\pi)^{-1}$ and yields the centered Gaussian density of variance $\sigma \gamma$:
  $$\frac{1}{\sqrt{2\pi\sigma\gamma}} \exp\left(-\frac{x^2}{2\sigma\gamma}\right).$$
  The source omits the $1/(2\pi)$ factor (placing $\sqrt{2\pi/\gamma}$ instead of $(\sqrt{2\pi\sigma\gamma})^{-1}$) and omits $\sigma$.
- **Counterexamples**: `not_tendsto_main_thm_unnormalized` (with `stdGaussianPDF`, $\sigma = 1$, $\gamma = 1$, $x = 0$, where $\Phi_N(0) = (2\pi)^{-1/2} \ne \sqrt{2\pi}$) and `not_tendsto_main_thm_unnormalized_two` ($\sigma = 2$, $\gamma = 1$, $x = 0$, where $\Phi_N(0) = (4\pi)^{-1/2} \ne \sqrt{2\pi}$) in [Errata.lean](Papers/arxiv_2412_15648/Errata.lean).
- **Amended formalization**: `local_limit_tendstoUniformly` and `local_limit_tendstoUniformly_of_paper_freq` in [LocalLimit.lean](Papers/arxiv_2412_15648/LocalLimit.lean), with non-degenerate witness `local_limit_stdGaussianPDF` in [Errata.lean](Papers/arxiv_2412_15648/Errata.lean).

### 2. Lemma 2 (Key Lemma): Missing Subscript `N` and Scale Factor `σ`

- **Source location**: `main.tex`, Lemma 2 (lines 394–399).
- **Statement in source**:
  $$\lim_{N \to \infty} \left\|\hat\Phi(y) - e^{-\gamma y^2 / 2}\right\|_{L^1_y(\mathbb{R})} = 0.$$
- **Note**: The subscript $N$ on $\hat\Phi_N$ is omitted, and the limiting Gaussian characteristic function is missing the factor $\sigma$ in the exponent. Since $\hat\Phi_N(y) = (\hat\rho(h_N y))^N \to e^{-\sigma\gamma y^2/2}$ (as also shown in the proof on line 417 via $N = (\sigma y^2)/t^2$), the $L^1$ limit is $e^{-\sigma\gamma y^2/2}$ rather than $e^{-\gamma y^2/2}$ when $\sigma \ge 2$.
- **Counterexample**: `not_tendsto_key_lemma_unscaled` in [Errata.lean](Papers/arxiv_2412_15648/Errata.lean) proves that for `stdGaussianPDF` with $\sigma = 2$ and $\gamma = 1$, the $L^1$ distance to $e^{-y^2/2}$ equals $\sqrt{2\pi} - \sqrt{\pi} > 0$ for every $N \ge 1$.
- **Amended formalization**: `key_lemma_tendsto_integral_sub` and `key_lemma_tendsto_integral_sub_neg` in [LocalLimit.lean](Papers/arxiv_2412_15648/LocalLimit.lean).

### 3. Section 2 Taylor Argument: Equating `|\hat\rho(t)|^2` with `(\hat\rho(t))^2`

- **Source location**: `main.tex`, line 314.
- **Statement in source**:
  $$|\hat\rho(t)|^{\frac{1}{t^2}} = \left((\hat\rho(t))^2\right)^{\frac{1}{2t^2}}.$$
- **Note**: For a non-symmetric density $\rho$ satisfying the integrable, centered, finite-variance assumptions, $\hat\rho(t)$ is generally complex-valued rather than real, so $|\hat\rho(t)|^2 \ne (\hat\rho(t))^2$ and real powers of $(\hat\rho(t))^2$ need not match $|\hat\rho(t)|^{1/t^2}$.
- **Counterexample**: `not_charFun_sq_eq_norm_sq` in [Errata.lean](Papers/arxiv_2412_15648/Errata.lean) constructs the smooth centered finite-variance mixture $\rho = \tfrac{1}{3} \mathcal{N}(-2, 1) + \tfrac{2}{3} \mathcal{N}(1, 1)$ and proves that $(\hat\rho(1))^2$ has strictly positive imaginary part, hence $(\hat\rho(1))^2 \ne |\hat\rho(1)|^2$.
- **Amended formalization**: `exists_norm_sq_charFun_le_one_sub` in [FourierBounds.lean](Papers/arxiv_2412_15648/FourierBounds.lean) bounds `‖charFun μ t‖^2` directly from the second-order complex Taylor expansion `charFun_isLittleO_two` via the triangle inequality.

### 4. High-Frequency Envelope Formula and Derivative

- **Source location**: `main.tex`, lines 465–474.
- **Statement in source**: Line 465 writes $|\hat\rho(t)|^{1/t^2} \le |C/t|^{1/(\sigma_- t^2)} = \exp(-(1/(\sigma_- t^2))\log(t/C))$, and line 471 writes
  $$-\frac{d}{dt}\left(\frac{1}{\sigma_- t^2}\log(t/C)\right) = -\frac{C}{\sigma_- t^3}(1 - 2\log t),$$
  concluding monotonicity from $t = \sqrt{e}$.
- **Note**: From the frequency condition $|\hat\rho(t)| \le C / |t|^{1/\sigma_-}$ (line 366), taking the $1/t^2$ power gives $\exp((\log C - \sigma_-^{-1}\log t)/t^2)$ (not $\exp(-(\sigma_- t^2)^{-1}\log(t/C))$, which moves $C$ outside the $1/\sigma_-$ exponent). Moreover, differentiating $-(\sigma_- t^2)^{-1}\log(t/C)$ equals $(\sigma_- t^3)^{-1}(2\log t - 1 - 2\log C)$ rather than $-(C/(\sigma_- t^3))(1 - 2\log t)$, and the true envelope $(C / t^{1/\sigma_-})^{1/t^2}$ is increasing on $[C^{\sigma_-}\sqrt{e}, \infty)$ rather than $[\sqrt{e}, \infty)$.
- **Counterexample**: `not_freqEnvelope_deriv_claim` in [Errata.lean](Papers/arxiv_2412_15648/Errata.lean) verifies on the admissible `stdGaussianPDF` parameters $T = 1 < \sqrt{e}$, $\gamma_- = 3/10 < 1$, $\sigma_- = 1$, and $C = T^{1/\sigma_-}(1 - \gamma_- T^2) = 7/10$ that all standing conditions hold and the derivative formula on line 471 fails at $t = \sqrt{e} > T$.
- **Amended formalization**: `freqEnvelope` and `strictMonoOn_freqEnvelope` in [FourierBounds.lean](Papers/arxiv_2412_15648/FourierBounds.lean).

### 5. Intermediate Majorant Bounds in the Key Lemma Proof

- **Source location**: `main.tex`, lines 488–510.
- **Statements in source**:
  - Line 488: $\left(\sup_{0 < t < y} |\hat\rho(t)|^{1/t^2}\right)^{\sigma y^2} \le e^{-\gamma_- / 2}$ for $y \in [0, y_0]$.
  - Line 497: $\left(|C/y|^{1/(\sigma_- y^2)}\right)^{\sigma y^2} \le C y^{-(1_+)}$ for $y \in (y_0, \infty)$.
- **Note**:
  - On $[0, y_0]$, the exponent $\sigma y^2$ is omitted from the right-hand side $e^{-\gamma_-/2}$. At $y = 0$, the left-hand side equals $1 > e^{-\gamma_-/2}$, and for small $y > 0$ (e.g. $y = 1/4$ with `stdGaussianPDF`, $\sigma = 2$, $\gamma_- = 3/10$), $(e^{-1/2})^{\sigma y^2} = e^{-1/16} > e^{-3/20}$. On the compact interval $[-y_0, y_0]$, the uniform bound $1$ suffices for $L^1$ integrability.
  - On $(y_0, \infty)$, raising $(C / y^{1/\sigma_-})^{1/y^2}$ to $\sigma y^2$ gives $C^\sigma y^{-\sigma/\sigma_-}$ (and $(|C/y|^{1/(\sigma_- y^2)})^{\sigma y^2} = C^{\sigma/\sigma_-} y^{-\sigma/\sigma_-}$), both exceeding $C y^{-\sigma/\sigma_-}$ when $C > 1$ and $\sigma > \sigma_- \ge 1$. Since $C^\sigma$ is constant in $y$, the tail remains integrable on $(y_0, \infty)$.
- **Counterexamples**: `not_remark_step_bound_at_zero`, `not_remark_step_bound_pos`, and `not_tail_power_bound_claim` in [Errata.lean](Papers/arxiv_2412_15648/Errata.lean); in particular, `not_tail_power_bound_claim` verifies all standing assumptions on `stdGaussianPDF` with $\sigma = 2$, $\sigma_- = 3/2$, $T = 3/2 < \sqrt{e}$, $\gamma_- = 1/10$, $C = (3/2)^{2/3}(31/40) > 1$, and $y = 5 \in (y_0, \infty)$, where both $(C/y^{1/\sigma_-})^{\sigma}$ and $(C/y)^{\sigma/\sigma_-}$ strictly exceed $C y^{-\sigma/\sigma_-}$.
- **Amended formalization**: `exists_dominating_L1_bound` in [FourierBounds.lean](Papers/arxiv_2412_15648/FourierBounds.lean).

## Source & Attribution

- **Title**: *A sufficient condition for local limit theorem*
- **Author(s)**: Kaoru Yoneda, Tsuyoshi Yoneda
- **Copyright**: Copyright © 2024 Kaoru Yoneda, Tsuyoshi Yoneda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.15648 (`arXiv:2412.15648v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: The Lean 4 formalization code and documentation in this package are licensed under the Apache License, Version 2.0 (Apache-2.0; https://www.apache.org/licenses/LICENSE-2.0).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, and counterexamples in `Papers.arxiv_2412_15648` are proved unconditionally from upstream libraries (`Mathlib` and `TauCeti`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all definitions and mathematical statements in Sections 1 and 2 of `main.tex`, using canonical upstream types (`MeasureTheory.convolution`, `MeasureTheory.charFun`, `MeasureTheory.Measure.charFunDensity`, `ProbabilityTheory.cdf`, `ProbabilityTheory.gaussianPDFReal`, and `ProbabilityTheory.gaussianReal`). Two headline statements (Theorem 1 and Lemma 2) and three intermediate calculations in Section 2 contain scale/normalization discrepancies in `main.tex` as written; the formalization proves the corrected statements in `FourierBounds.lean` and `LocalLimit.lean` and proves explicit counterexamples to the literal text in `Errata.lean` (see `## Formalization Notes`).

## Module Map

- [Papers/arxiv_2412_15648.lean](Papers/arxiv_2412_15648/) — root export module for `Papers.arxiv_2412_15648`.
- [Convolution.lean](Papers/arxiv_2412_15648/Convolution.lean) — Section 1 CDF properties (`cdf_bounds`, `prob_Ioc_eq_cdf_sub`), discretization grid bounds (`discretization_sandwich`, `discretization_indep_split`), binary and $n$-fold PDF convolution laws (`hasLaw_add_withDensity_convolution`, `pdf_add_eq_convolution`, `foldConv`, `hasLaw_sum_withDensity_foldConv`), iterated convolution `iterConv`, rescaling `scaleDensity`, step scale `stepScale`, and `N`-fold rescaled convolution `scaledIterConv`.
- [FourierBounds.lean](Papers/arxiv_2412_15648/FourierBounds.lean) — Section 2 moment and Fourier estimates: positivity of the second moment (`second_moment_pos`), $C^2$ regularity and quadratic Taylor bound for the characteristic function (`contDiff_two_charFun`, `charFun_isLittleO_two`, `exists_norm_sq_charFun_le_one_sub`), monotonicity of $(1-s)^{1/s}$ (`strictAntiOn_one_sub_rpow_inv`, `norm_charFun_rpow_le_exp`), strict contraction `‖charFun μ t‖ < 1` for $t \ne 0$ (`norm_charFun_lt_one_of_ne_zero`), pointwise convergence of `charFun (Φ_N)` (`tendsto_charFun_scaledIterConv`), and the uniform $L^1(\mathbb{R})$ dominating envelope (`freqEnvelope`, `exists_dominating_L1_bound`).
- [LocalLimit.lean](Papers/arxiv_2412_15648/LocalLimit.lean) — repaired $L^1(\mathbb{R})$ convergence Key Lemma (`key_lemma_tendsto_integral_sub`, `key_lemma_tendsto_integral_sub_neg`), continuity and pointwise Fourier inversion for `Φ_N` when $N \ge \sigma + 1$ (`continuous_scaledIterConv`, `scaledIterConv_eq_charFunDensity`), repaired Main Theorem giving uniform convergence to `gaussianPDFReal 0 ((σ * γ).toNNReal)` (`local_limit_tendstoUniformly`, `local_limit_tendstoUniformly_of_paper_freq`), and the combined i.i.d. random-variable theorem (`local_limit_iid_sum`).
- [Errata.lean](Papers/arxiv_2412_15648/Errata.lean) — non-degenerate witness `stdGaussianPDF` verifying joint satisfiability of the hypotheses (`local_limit_stdGaussianPDF`), together with compiling counterexamples (`not_tendsto_key_lemma_unscaled`, `not_tendsto_main_thm_unnormalized`, `not_tendsto_main_thm_unnormalized_two`, `not_charFun_sq_eq_norm_sq`, `not_freqEnvelope_deriv_claim`, `not_remark_step_bound_at_zero`, `not_remark_step_bound_pos`, and `not_tail_power_bound_claim`).
- `## Formalization Notes` — detailed list of source statement discrepancies and their repairs.
