# Weighted Tensorized Fractional Brownian Textures (`arXiv:2406.03313`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Weighted tensorized fractional Brownian textures* by Céline Esser,
Claire Launay, Laurent Loosveldt, and Béatrice Vedel (`arXiv:2406.03313`, staged source dated
2025-04-09), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered while formalizing Section
4 of Céline Esser, Claire Launay, Laurent Loosveldt, and Béatrice Vedel, *Weighted tensorized
fractional Brownian textures* (`arXiv:2406.03313`, staged source `WTFBT_Gretsi.tex` dated
2025-04-09), together with the corresponding Lean 4 counterexamples and sharp amended statements
in `Papers/arxiv-2406.03313/Variance.lean`.

---

### 1. Divergence of the Integral Expression in Equation `(5)` (`eq:Constante`)

- **Source location**: `WTFBT_Gretsi.tex`, Section 4, lines 227–238 (`eq:Constante`), in
  `arXiv:2406.03313` (2025-04-09).
- **Statement in source**: In the proof of Proposition 4.1 (`prop:variancerect`), for
  $\lvert h_1\rvert \ge \lvert h_2\rvert$, the lower bound
  $$\bigl(\phi_{\alpha, H}(\tfrac{\eta_1}{h_1}, \tfrac{\eta_2}{h_2})\bigr)^2 \ge \frac{\min(\lvert\eta_1\rvert, \lvert\eta_2\rvert)^{2 H_\alpha^- + 1} \lvert\eta_2\rvert^{2 H_\alpha^+ + 1}}{\lvert h_1\rvert^{2 H_\alpha^- + 1} \lvert h_2\rvert^{2 H_\alpha^+ + 1}}$$
  is used to bound the variance by $c_1 \lvert h_1\rvert^{2 H_\alpha^-} \lvert h_2\rvert^{2 H_\alpha^+}$ with
  $$c_1 = \int_{\mathbb{R}^2} \frac{\lvert e^{i\eta_1} - 1\rvert^2 \lvert e^{i\eta_2} - 1\rvert^2}{\min(\lvert\eta_1\rvert, \lvert\eta_2\rvert)^{2 H_\alpha^- + 1} \lvert\eta_2\rvert^{2 H_\alpha^+ + 1}} \,\mathrm{d}\boldsymbol{\eta}.$$
- **Note**: For **every** $\alpha \in [0, 1]$ and $H \in (0, 1)$, this integral
  diverges to $+\infty$. On the horizontal strip where $\eta_2 \in [1, 2]$ and $\eta_1 \ge 2$, one
  has $\min(\lvert\eta_1\rvert, \lvert\eta_2\rvert) = \eta_2$, so the denominator equals
  $\eta_2^{4H + 2} \le 2^{4H + 2}$ independently of $\eta_1$, whereas
  $\lvert e^{i\eta_1} - 1\rvert^2 \ge 2$ on each periodic interval
  $[2\pi(k + 1) + \frac{\pi}{2}, 2\pi(k + 1) + \frac{3\pi}{2}]$ ($k \in \mathbb{N}$).
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2406_03313.lintegral_constanteIntegrand_eq_top` and
    `Papers.arxiv_2406_03313.not_integrable_constanteIntegrand` prove that
    `constanteIntegrand α H` has Lebesgue integral `⊤` and is non-integrable on $\mathbb{R}^2$ for
    all $\alpha \in [0, 1]$ and $H \in (0, 1)$.
- **Amended bound**: Using the pointwise lower bound
  $\phi_{\alpha, H}(\xi_1, \xi_2) \ge \lvert\xi_1\rvert^{H_\alpha^- + 1/2} \lvert\xi_2\rvert^{H_\alpha^+ + 1/2}$
  for $\alpha \ge 0, H \ge 0$ (`phi_ge_fst_hurstMinus_mul_snd_hurstPlus`) before rescaling factors
  the upper bound into the product of two convergent one-dimensional fractional Brownian spectral
  integrals `rectVarianceConst α H = oneDimSpectralConst (H_α^-) * oneDimSpectralConst (H_α^+)`
  whenever $H_\alpha^- = (1 - \alpha) H \in (0, 1)$ and $H_\alpha^+ = (1 + \alpha) H \in (0, 1)$,
  i.e. whenever $\alpha \in [0, 1)$ and $(1 + \alpha) H < 1$ (`rectVarianceConst_pos`).

---

### 2. Parameter Regime in Proposition 4.1 (`prop:variancerect`)

- **Source location**: `WTFBT_Gretsi.tex`, Section 4, lines 207–214 (`prop:variancerect`),
  in `arXiv:2406.03313` (2025-04-09).
- **Statement in source**: Proposition 4.1 states that for all $\alpha \in [0, 1]$ and
  $H \in (0, 1)$, there exists a constant $c_1 > 0$ such that for all $x, h \in \mathbb{R}^2$,
  $$\mathbb{E}\bigl(\lvert\Delta X^{\alpha, H}_{(h_1, h_2); (x_1, x_2)}\rvert^2\bigr) \le c_1 \bigl(\max\{\lvert h_1\rvert, \lvert h_2\rvert\}^{1-\alpha} \min\{\lvert h_1\rvert, \lvert h_2\rvert\}^{1+\alpha}\bigr)^{2H}.$$
- **Note**: Because $H_\alpha^- = (1 - \alpha) H$ vanishes at $\alpha = 1$ and
  $H_\alpha^+ = (1 + \alpha) H$ reaches or exceeds the smooth threshold $1$ when
  $(1 + \alpha) H \ge 1$, the stated inequality holds **if and only if** $\alpha < 1$ and
  $(1 + \alpha) H < 1$:
  1. **Boundary $\alpha = 1$** ($H \in (0, 1)$): Taking $x = (0, 0)$ and $h = (R, 1)$ with
     $R = 2\pi(N + 1) \ge 1$ makes the right-hand side equal to the constant $c_1$ (since
     $R^{1-1} \cdot 1^2 = 1$), while the exact second moment grows unboundedly like a harmonic sum
     $\gtrsim \sum_{k=0}^{N-1} (k + 1)^{-1} \to +\infty$ as $N \to \infty$.
  2. **Supercritical regime $(1 + \alpha) H > 1$** (e.g. $\alpha = 1/2, H = 4/5$, where
     $(1 + \alpha) H = 6/5 > 1$): Taking $x = (0, 0)$ and $h = (1, \varepsilon)$ with
     $\varepsilon \in (0, 1/2]$ yields $\mathbb{E}[\lvert\Delta X^{\alpha, H}_{(1, \varepsilon); 0}\rvert^2] \ge K_2 \varepsilon^2$
     from the low-frequency box $[1, 2]^2$, which exceeds $c_1 \varepsilon^{2(1+\alpha)H}$ as
     $\varepsilon \to 0^+$.
  3. **Critical boundary $(1 + \alpha) H = 1$** (e.g. $\alpha = 1/2, H = 2/3$): Taking
     $x = (0, 0)$ and $h = (1, 2^{-(N+1)})$ and summing over $N$ dyadic shells
     $[1, 2] \times [2^{k+1}, 2^{k+2})$ produces a logarithmic factor
     $\mathbb{E}[\lvert\Delta X^{\alpha, H}_{(1, \varepsilon); 0}\rvert^2] \ge N \delta \varepsilon^2$,
     violating $\le c_1 \varepsilon^2$ for large $N$.
- **Lean counterexamples (on the canonical Gaussian WTFBF satisfying all standing assumptions)**:
  - `Papers.arxiv_2406_03313.not_propVarianceRectBound_of_alpha_eq_one` and concrete witness
    `Papers.arxiv_2406_03313.not_propVarianceRectBound_canonical_alpha_one` ($\alpha = 1, H = 1/2$).
  - `Papers.arxiv_2406_03313.not_propVarianceRectBound_of_one_lt_hurstPlus` and concrete witness
    `Papers.arxiv_2406_03313.not_propVarianceRectBound_canonical_supercritical`
    ($\alpha = 1/2, H = 4/5$).
  - `Papers.arxiv_2406_03313.not_propVarianceRectBound_of_hurstPlus_eq_one` and concrete witness
    `Papers.arxiv_2406_03313.not_propVarianceRectBound_canonical_critical`
    ($\alpha = 1/2, H = 2/3$).
- **Sharp amended statements**:
  - **Exact characterization (`exists_variance_rectIncrement_bound_iff`, `exists_variance_rectIncrement_bound_canonical_iff`)**:
    For all $\alpha \in [0, 1]$ and $H \in (0, 1)$, `PropVarianceRectBound` holds if and only if
    $\alpha < 1$ and $(1 + \alpha) H < 1$ (proved positively in `variance_rectIncrement_le` and
    `exists_variance_rectIncrement_le`).
  - **Supercritical variance bound (`variance_rectIncrement_superCritical_le`, `exists_variance_rectIncrement_superCritical_le`)**:
    When $\alpha \in [0, 1)$, $H \in (0, 1)$, and $(1 + \alpha) H > 1$, there exists an explicit
    positive constant `superCriticalVarianceConst α H > 0` such that for all $x, h \in \mathbb{R}^2$,
    $$\mathbb{E}\bigl(\lvert\Delta X^{\alpha, H}_{h; x}\rvert^2\bigr) \le c_1 \max\{\lvert h_1\rvert, \lvert h_2\rvert\}^{4H - 2} \min\{\lvert h_1\rvert, \lvert h_2\rvert\}^2.$$

## Source & Attribution

- **Title**: *Weighted tensorized fractional Brownian textures*
- **Author(s)**: Céline Esser, Claire Launay, Laurent Loosveldt, Béatrice Vedel
- **Copyright**: Copyright © 2025 Céline Esser, Claire Launay, Laurent Loosveldt, Béatrice Vedel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03313v2 (`arXiv:2406.03313v2`, staged source dated 2025-04-09); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Weighted tensorized fractional Brownian fields (WTFBF) interpolate between fractional Brownian
sheets ($\alpha = 0$) and fields with isotropic regularity ($\alpha = 1$) via directional Hurst
indices $H_\alpha^+ = (1 + \alpha) H$ and $H_\alpha^- = (1 - \alpha) H$ for $\alpha \in [0, 1]$ and
$H \in (0, 1)$. Every mathematical definition, proposition, spectral identity, anisotropic
operator-scaling extension, and discrete spectral simulation result stated and proved in Sections
2–6 of `WTFBT_Gretsi.tex` is formalized under standard Lean axioms:

1. **Harmonizable spectral kernels and $L^2(\mathbb{R}^2; \mathbb{C})$ integrability (Sections 2 & 5)**:
   The spectral symbols $\phi_{\alpha, H}$ (`phi`) and $\phi_{\alpha, H, \beta_1, \beta_2}$
   (`phiAniso`) and the kernels $\mathcal{K}^{\alpha, H}_x$ (`kernel`) and
   $\mathcal{K}^{\alpha, H, \beta_1, \beta_2}_x$ (`kernelAniso`) are shown to belong to
   $L^2(\mathbb{R}^2; \mathbb{C})$ across the full parameter domains $\alpha \in [0, 1], H \in (0, 1)$
   (`memLp_kernel_two`) and $\beta_1, \beta_2 \in (0, 2)$, $\beta_1 + \beta_2 = 2$,
   $\max(\beta_1, \beta_2) - 1 < 2H < 3\min(\beta_1, \beta_2) - 1$ (`memLp_kernelAniso_two`), with
   strictly positive $L^2$ norm whenever $x_1 \neq 0$ and $x_2 \neq 0$ (`kernelLp_ne_zero`,
   `kernelAnisoLp_ne_zero`).
2. **Real-valuedness of the Fourier transform and Hermitian Gaussian stochastic integral (Section 2)**:
   The imaginary part of the inverse Fourier integrand of $\mathcal{K}^{\alpha, H}_x$ is rewritten
   as a combination of four sines (`kernel_fourier_integrand_im_eq`), proved odd in $\xi$
   (`kernel_fourier_integrand_im_odd`), and shown to have zero integral on symmetric frequency boxes
   (`integral_box_kernel_fourier_im_eq_zero`), while the global $L^2$ Bochner–Plancherel transform
   has almost-everywhere zero imaginary part (`bochnerPlancherelEquiv_kernel_im_ae_zero`). The
   harmonizable Gaussian stochastic integral against $\mathrm{d}\widehat{W}(\xi)$ is modeled via
   `IsHermitianSpectralGaussianIntegral` and unconditionally instantiated on the canonical Kolmogorov
   path space `(SpectralSampleSpace, canonicalSpectralLaw)` via `canonicalSpectralIntegral`
   (`isHermitianSpectralGaussianIntegral_canonical`).
3. **Self-similarity and stationarity of rectangular increments (Section 3)**:
   Both path-space law equality and equality of finite-dimensional distributions (`EqInFDD`) are
   proved for $\{X^{\alpha, H}_{a x}\}_{x \in \mathbb{R}^2} \stackrel{(d)}{=}
   \{a^{2H} X^{\alpha, H}_x\}_{x \in \mathbb{R}^2}$ for all $a > 0$ (`map_wtfbf_smul_eq`,
   `eqInFDD_canonicalWtfbf_smul`) and for stationarity of rectangular increments
   (`rectIncrement`, `HasStationaryRectIncrements`, `charFun_rectIncrement_wtfbf_eq`,
   `hasStationaryRectIncrements_canonicalWtfbf`). Under the unit-isometry convention
   $\mathbb{E}[\lvert I(f)\rvert^2] = \lVert f\rVert_{L^2}^2$ used in Section 4, the Gaussian
   characteristic-function prefactor is $1/2 = \frac{1}{2\pi}\int_0^{2\pi} \cos^2\theta\,\mathrm{d}\theta$
   (`gaussianCharFunConst_eq_half`).
4. **Variance of rectangular increments and Section 4 parameter-regime characterization (Section 4)**:
   As documented in `## Formalization Notes`, two statement discrepancies arise in Section 4:
   - The integral defining $c_1$ in equation `(5)` (`eq:Constante`) diverges to $+\infty$ for all
     $\alpha \in [0, 1]$ and $H \in (0, 1)$ (`lintegral_constanteIntegrand_eq_top`,
     `not_integrable_constanteIntegrand`).
   - The variance upper bound of Proposition 4.1 (`prop:variancerect`),
     $$\mathbb{E}[\lvert\Delta X^{\alpha, H}_{h; x}\rvert^2] \le c_1 \bigl(\max\{\lvert h_1\rvert, \lvert h_2\rvert\}^{1-\alpha}\min\{\lvert h_1\rvert, \lvert h_2\rvert\}^{1+\alpha}\bigr)^{2H},$$
     holds if and only if $\alpha \in [0, 1)$ and $(1 + \alpha) H < 1$
     (`exists_variance_rectIncrement_bound_iff`, `exists_variance_rectIncrement_bound_canonical_iff`).
     Explicit counterexamples refute the bound when $\alpha = 1$, when $(1 + \alpha) H = 1$, and
     when $(1 + \alpha) H > 1$, while in the supercritical regime $\alpha \in [0, 1)$ and
     $(1 + \alpha) H > 1$ the field instead satisfies the sharp universal bound
     $c_1 \max(\lvert h_1\rvert, \lvert h_2\rvert)^{4H - 2} \min(\lvert h_1\rvert, \lvert h_2\rvert)^2$
     (`variance_rectIncrement_superCritical_le`).
   - The unproved prose remark at the end of Section 4 citing Esser–Loosveldt–Vedel (2024) for
     local rectangular Hölder modifications is external background and is outside the scope of this
     formalization.
5. **Anisotropic operator-scaling extension (Section 5)**:
   The diagonal matrix power $a^D = \exp((\ln a) D) = \mathrm{diag}(a^{\beta_1}, a^{\beta_2})$ for
   $D = \mathrm{diag}(\beta_1, \beta_2)$ (`diagMatrixPower`, `exp_log_smul_diagonal_eq`,
   `exp_log_smul_diagonal_eq_tsum`, `mulVec_exp_log_smul_diagonal`) and the anisotropic field
   `anisoWtfbf` / `canonicalAnisoWtfbf` satisfy the operator-scaling law
   $\{X^{\alpha, H, \beta_1, \beta_2}_{a^D x}\} \stackrel{(d)}{=}
   \{a^{2H} X^{\alpha, H, \beta_1, \beta_2}_x\}$ (`eqInFDD_canonicalAnisoWtfbf_diagMatrixPower`),
   stationary rectangular increments (`hasStationaryRectIncrements_canonicalAnisoWtfbf`), recovery
   of `wtfbf` at $\beta_1 = \beta_2 = 1$ (`anisoWtfbf_one_one`), and concrete non-degeneracy at the
   Figure 2 parameter benchmarks $(H, \beta_1, \beta_2) = (0.4, 0.7, 1.3)$ and $(0.6, 0.85, 1.15)$.
6. **Discrete spectral simulation (Section 6)**:
   The two-step discrete Fourier transform scheme (`simY1`, `simY2`, `simField`) driven by a
   $(2M) \times (2M)$ array of independent isotropic complex Gaussian variables (`simGaussianLaw`)
   is shown to define a centered Gaussian process (`isGaussianProcess_simField`) with exact mean
   zero, exact skewness zero for the field, its rectangular increments, and its rescaled copies
   (`simSkewness_simField`, `simSkewness_simRectIncrement`, `simSkewness_simRescaledField`), exact
   stationarity of discrete rectangular increments (`identDistrib_simRectIncrement_simField`), and
   strictly positive variance for the WTFBF simulation field at the paper's benchmark $M = 512$,
   $H = 0.3$, $\alpha = 0.5$ (`variance_wtfbfSimField_benchmark_512`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| Section 2 (`eqn:defchamp`, kernels & $L^2$ membership) | `Papers/arxiv-2406.03313/Defs.lean` | `hurstPlus`, `hurstMinus`, `phi`, `kernel`, `memLp_kernel_two`, `kernelLp`, `kernelLp_ne_zero` |
| Section 2 (Fourier reality & Gaussian spectral integral) | `Papers/arxiv-2406.03313/SpectralIntegral.lean` | `kernel_fourier_integrand_im_eq`, `integral_box_kernel_fourier_im_eq_zero`, `bochnerPlancherelEquiv_kernel_im_ae_zero`, `IsHermitianSpectralGaussianIntegral`, `canonicalSpectralLaw`, `canonicalSpectralIntegral` |
| Section 3 (`prop:selfsimilar`, `def:rectangular`, `prop:stat`) | `Papers/arxiv-2406.03313/Basic.lean` | `wtfbf`, `canonicalWtfbf`, `EqInFDD`, `eqInFDD_canonicalWtfbf_smul`, `rectIncrement`, `HasStationaryRectIncrements`, `charFun_rectIncrement_wtfbf_eq`, `hasStationaryRectIncrements_canonicalWtfbf` |
| Section 4 (`prop:variancerect`, `eq:Constante`) | `Papers/arxiv-2406.03313/Variance.lean` | `integral_rectIncrement_sq_eq_spectral`, `constanteIntegrand`, `lintegral_constanteIntegrand_eq_top`, `PropVarianceRectBound`, `variance_rectIncrement_le`, `exists_variance_rectIncrement_bound_iff`, `variance_rectIncrement_superCritical_le` |
| Section 5 (`eqn:OpScalingExtension`, operator scaling) | `Papers/arxiv-2406.03313/Defs.lean`, `Papers/arxiv-2406.03313/Basic.lean` | `phiAniso`, `kernelAniso`, `memLp_kernelAniso_two`, `diagMatrixPower`, `exp_log_smul_diagonal_eq`, `anisoWtfbf`, `canonicalAnisoWtfbf`, `eqInFDD_canonicalAnisoWtfbf_diagMatrixPower` |
| Section 6 (`table_simu`, discrete spectral simulation) | `Papers/arxiv-2406.03313/Simulation.lean`, `Papers/arxiv-2406.03313/Basic.lean` | `simY1`, `simY2`, `simField`, `simGaussianLaw`, `isGaussianProcess_simField`, `identDistrib_simRectIncrement_simField`, `simSkewness_simField`, `wtfbfSimField`, `variance_wtfbfSimField_benchmark_512` |
| Umbrella re-export | `Papers/arxiv-2406.03313.lean` | Re-exports all modules under `namespace Papers.arxiv_2406_03313` |
