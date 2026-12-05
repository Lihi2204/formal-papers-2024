# Calculating Spectra by Sequential High-Pass Filtering (`arXiv:2412.11891v1`)

This directory contains a complete Lean 4 formalization of the mathematical definitions, high-order filtering kernel constructions, asymptotic power-law scaling theorems, energy conservation laws, and 2nd-order structure function comparisons from `arXiv:2412.11891v1`.

## Formalization Notes

The notes below record minor typographical and notational discrepancies identified between the compiled LaTeX source of **Dongxiao Zhao and Hussein Aluie, *"Calculating Spectra by Sequential High-Pass Filtering"*, `arXiv:2412.11891v1` (`ex_article.tex`)** and the exact mathematical identities proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Omitted Square on $x_0$ in the 3rd-Order Multi-Gaussian Kernel Formula (Eq. 17)

- **Source location**: `ex_article.tex`, Section 3.2, line 198 (compiled Eq. 17, following  at Eq. 15 and the moment system at Eq. 16).
- **Note**: For the 3rd-order multi-Gaussian kernel
  $$G^{\mathrm{p3}}_\ell(x) = c\,G_\ell(x) - c'\,G_{\ell'}(x - x_0) - c'\,G_{\ell'}(x + x_0),$$
  eq. (17) in `arXiv:2412.11891v1` states
  $$c' = \frac{c - 1}{2}, \qquad x_0 = \frac{c\,\ell^2}{12(c - 1)} - \frac{\ell'^2}{12},$$
  omitting the square on the left-hand side $x_0$.
- **Derivation and figure confirmation**: Using the Gaussian variance $\int_{-\infty}^{\infty} x^2 G_\ell(x)\,\mathrm{d}x = \frac{\ell^2}{12}$ from eq. (14), translating $G_{\ell'}$ by $\pm x_0$ shifts its second moment to $\frac{\ell'^2}{12} + x_0^2$. Imposing $\int_{-\infty}^{\infty} x^2 G^{\mathrm{p3}}_\ell(x)\,\mathrm{d}x = 0$ (eq. 16) with $2c' = c - 1$ gives
  $$c\,\frac{\ell^2}{12} - (c - 1)\left(\frac{\ell'^2}{12} + x_0^2\right) = 0 \implies x_0^2 = \frac{c\,\ell^2}{12(c - 1)} - \frac{\ell'^2}{12}.$$
  At the parameters of Figure 1 (, $c = 1.1$, $\ell = \pi/4$, $\ell' = \ell/2$), this gives $x_0 = \sqrt{43\pi^2/768} \approx 0.743$, matching the negative side-lobes near $x \approx \pm 0.75$ in Figure 1, whereas the un-squared expression evaluates to $0.5526$ and leaves a nonzero second moment $(c - 1)(x_0 - x_0^2) \neq 0$.
- **Lean counterexample**: `Papers.arxiv_2412_11891.literal_gaussP3_second_moment_ne_zero` in `Papers/arxiv_2412_11891/Kernels.lean` evaluates the second moment of the literal un-squared formula at $c = 11/10$, $\ell = \pi/4$, $\ell' = \ell/2$ and proves it is nonzero.
- **Amended formalization**: `Papers.arxiv_2412_11891.multiGaussianP3Kernel`, `secondMoment_multiGaussianP3Kernel`, and `isPthOrderKernel_multiGaussianP3Kernel_paper_params` in `Papers/arxiv_2412_11891/Kernels.lean`.

### 2. Omitted $(-i)^n$ Factor in the Moments–Derivatives Identity (Eq. 10)

- **Source location**: `ex_article.tex`, Section 3.1, line 155 (compiled Eq. 10, ).
- **Note**: Eq. (10) in `arXiv:2412.11891v1` writes $\int_{-\infty}^{+\infty} \mathrm{d}x\, x^n G(x) = \widehat{G}^{(n)}(k)\big|_{k=0}$ without the Fourier differentiation factor $(-i)^n$ (or $(+i)^n$ under the conjugate sign convention). For the normalized Gaussian $G(x) = (2\pi)^{-1/2} e^{-x^2/2}$ (line 141) at $n = 2$, $\int_{-\infty}^{+\infty} x^2 G(x)\,\mathrm{d}x = 1 > 0$ whereas $\widehat{G}(k) = e^{-k^2/2}$ has $\widehat{G}^{(2)}(0) = -1 < 0$. Because $(-i)^n \neq 0$, all vanishing-moment and non-vanishing-moment equivalences in eqs. (11)–(13) remain unaffected.
- **Amended formalization**: `Papers.arxiv_2412_11891.iteratedDeriv_kernelFourier1D_zero` in `Papers/arxiv_2412_11891/Kernels.lean`, proving $\widehat{G}^{(n)}(0) = (-i)^n \int_{-\infty}^{\infty} x^n G(x)\,\mathrm{d}x$.

### 3. Omitted $\mathrm{d}/\mathrm{d}k_\ell$ Operator in the First Display Line of Eq. (19) and Appendix A Eq. (26)

- **Source location**: `ex_article.tex`, Section 3.3, line 216 (compiled Eq. 19, ), and Appendix A, line 364 (compiled Eq. 26).
- **Note**: The first display line of eq. (19) (and its repetition in Appendix A, eq. 26) writes $\overline{E}'(k_\ell) = -\int_0^\infty \mathrm{d}k\, |1 - \widehat{G}(k/k_\ell)|^2 E(k)$ without $\frac{\mathrm{d}}{\mathrm{d}k_\ell}$, whereas the immediately following split into low-wavenumber (`term I`) and high-wavenumber (`term II`) integrals on lines 217 and 365 includes $\frac{\mathrm{d}}{\mathrm{d}k_\ell}$ in accordance with eq. (18), $\overline{E}'(k_\ell) \equiv -\frac{\mathrm{d}}{\mathrm{d}k_\ell}\mathcal{E}'(k_\ell)$.
- **Amended formalization**: `Papers.arxiv_2412_11891.spectralHighPassSpectrum`, `hasDerivAt_spectralCumHighPassEnergy`, and `spectralHighPassSpectrum_eq_termI_add_termII` in `Papers/arxiv_2412_11891/Asymptotics.lean`.

## Source & Attribution

- **Title**: *Calculating Spectra by Sequential High-Pass Filtering*
- **Author(s)**: Dongxiao Zhao, Hussein Aluie
- **Copyright**: Copyright © 2024 Dongxiao Zhao, Hussein Aluie (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2412.11891](https://arxiv.org/abs/2412.11891) (`arXiv:2412.11891v1`, arXiv `physics.flu-dyn`, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is provided on an "as-is" basis without warranties or conditions of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2412_11891.lean` and `Papers/arxiv_2412_11891/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from `arXiv:2412.11891v1` by translating its mathematical definitions, equations, and theorems into formal Lean 4 statements and proofs. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, and theorems in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external megatheorems or conditional open-conjecture hypotheses:

1. **Preliminaries: Periodic Fourier Spectra & Spatial Filtering (Section 2, , Eqs. 1–7, and Section 3.3, Eq. 18)**:
   - Spatial mean $\langle f \rangle$ on the $n$-torus `UnitAddTorus (Fin n)` (`periodicMean`, `mFourierCoeff_zero_eq_periodicMean`), spherical-shell Fourier spectrum $E(k) = \sum_{k - 1/2 < |\mathbf{k}| \le k + 1/2} \frac{1}{2}|\hat{f}(\mathbf{k})|^2$ (`fourierShellSpectrum`, Eq. 3), and Plancherel's shell identity $\frac{1}{2}\langle |f|^2 \rangle = \sum_{k=0}^\infty E(k)$ (`plancherel_shell_sum`, Eq. 4, ).
   - Dilated spatial kernels $G_\ell(\mathbf{r}) = \ell^{-n} G(\mathbf{r}/\ell)$ (`dilatedKernel`, `dilatedKernel1D`), normalization and symmetry under dilation (`IsNormalizedEvenKernel`, `integral_dilatedKernel`), low-pass coarse-graining $\overline{u}_\ell = G_\ell \star u$ (`lowPassFilter`, `lowPassFilter_eq_convolution`, Eq. 5, ), and high-pass subscale residual $u'_\ell = u - \overline{u}_\ell$ (`highPassFilter`, Eq. 6).
   - Sequential low-pass filtering spectrum $\overline{E}(k_\ell) = \frac{\mathrm{d}}{\mathrm{d}k_\ell}\mathcal{E}(k_\ell) = -\frac{\ell^2}{L}\frac{\mathrm{d}}{\mathrm{d}\ell}\mathcal{E}(L/\ell)$ (`lowPassSpectrum`, `lowPassSpectrum_eq_scale_deriv`, Eq. 7, ) and high-pass filtering spectrum $\overline{E}'(k_\ell) = -\frac{\mathrm{d}}{\mathrm{d}k_\ell}\mathcal{E}'(k_\ell) = \frac{\ell^2}{L}\frac{\mathrm{d}}{\mathrm{d}\ell}\mathcal{E}'(L/\ell)$ (`highPassSpectrum`, `highPassSpectrum_eq_scale_deriv`, Eq. 18, ).

2. **High-Order Filtering Kernels & Taylor Remainder Factorization (Section 3.1, Eqs. 8–13, and Section 3.2, , Eqs. 14–17)**:
   - 1D kernel Fourier transform $\widehat{G}(k) = \int_{-\infty}^\infty G(x) e^{-ikx}\,\mathrm{d}x$ (`kernelFourier1D`, bridged to `Real.fourierIntegral` via `kernelFourier1D_eq_fourier`), real-valuedness for even kernels (`kernelFourier1D_real_of_even`), smoothness under rapid spatial decay (`HasRapidDecay1D`, `contDiff_kernelFourier1D`), and the moments–derivatives relation $\widehat{G}^{(n)}(0) = (-i)^n \int_{-\infty}^\infty x^n G(x)\,\mathrm{d}x$ (`iteratedDeriv_kernelFourier1D_zero`, Eq. 10, ).
   - Definition of $p$-th order kernels (`IsPthOrderKernel`, Eq. 11, ), odd-order theorem (`IsPthOrderKernel.odd_order`), and smooth Taylor remainder factorization $\widehat{G}(k) = 1 + k^{p+1}\phi(k)$ with $\phi(0) \neq 0$ and $\phi'(0) = 0$ (`kernelRemainderPhi`, `kernelFourier1D_re_eq_one_add_pow_mul_phi`, `kernelRemainderPhi_zero_ne_zero`, `deriv_kernelRemainderPhi_zero`, Eqs. 12–13, , ).
   - Explicit 1st-order top-hat kernel (`topHatKernel`, `isPthOrderKernel_topHatKernel_one`, `kernelFourier1D_topHatKernel_one`, Eq. 8, ), 1st-order Gaussian kernel (`gaussianKernel1D`, `gaussianKernelND`, `kernelFourier1D_gaussianKernel1D`, `isPthOrderKernel_gaussianKernel1D_one`, Eq. 14, ), and 3rd-order multi-Gaussian kernel $G^{\mathrm{p3}}_\ell$ (`multiGaussianP3Kernel`, `isPthOrderKernel_multiGaussianP3Kernel`, `isPthOrderKernel_multiGaussianP3Kernel_paper_params`, Eqs. 15–17, ), along with the counterexample `literal_gaussP3_second_moment_ne_zero` to the literal un-squared $x_0$ expression in Eq. (17) (see `## Formalization Notes`).

3. **Asymptotic Power-Law Scaling of the High-Pass Filtering Spectrum (Section 3.3, Eqs. 19–20, and Appendix A, Eqs. 26–28)**:
   - High-pass spectral transfer function $|1 - \widehat{G}(s)|^2$ (`highPassTransferFn`), continuous spectral representation $\overline{E}'(k_\ell) = -\int_0^\infty \mathrm{d}k\, \frac{\mathrm{d}}{\mathrm{d}k_\ell}|1 - \widehat{G}(k/k_\ell)|^2 E(k)$ (`spectralCumHighPassEnergy`, `spectralHighPassSpectrum`, `hasDerivAt_spectralCumHighPassEnergy`, Eqs. 19 & 26, ), and periodic torus Fourier multiplier identities (`mFourierCoeff_torusLowPassFilter1D`, `mFourierCoeff_torusHighPassFilter1D`).
   - Decomposition $\overline{E}'(k_\ell) = \mathrm{I}(k_\ell) + \mathrm{II}(k_\ell)$ at transition wavenumber $k_a$ (`highPassTermI`, `highPassTermII`, `spectralHighPassSpectrum_eq_termI_add_termII`), low-wavenumber scaling $k_\ell^{2p+3}\mathrm{I}(k_\ell) \to (2p+2)\phi(0)^2\int_0^{k_a} k^{2p+2} E(k)\,\mathrm{d}k$ (`tendsto_highPassTermI_mul_rpow`, Eq. 27, ), and high-wavenumber rescaling (Appendix A) yielding $k_\ell^{-\alpha}$ for $\alpha < 2p+3$ (`tendsto_highPassTermII_mul_rpow_shallow`) and $O(k_\ell^{-(2p+3)})$ for $\alpha > 2p+3$ (`tendsto_highPassTermII_mul_rpow_steep`).
   - Main asymptotic scaling theorem (`highPassSpectrum_scaling_shallow`, `highPassSpectrum_scaling_steep`, Eq. 20  & Eq. 28 ) and concrete instantiations for $p = 1$ ($\alpha < 5$ vs. $\alpha > 5$) and $p = 3$ ($\alpha < 9$ vs. $\alpha > 9$) (`gaussianKernel1D_one_scaling_shallow`, `topHatKernel_one_scaling_shallow`, `multiGaussianP3Kernel_scaling_shallow`, `multiGaussianP3Kernel_joint_scaling_inhabited`).

4. **Energy Conservation & 2nd-Order Structure Function Comparison (Section 3.3, Eqs. 21–22, Section 5, , Eqs. 23–24 & Section 1.2 Footnote 1, and Section 6, , Eq. 25)**:
   - Fundamental Theorem of Calculus energy conservation $\frac{1}{2}\langle |u|^2 \rangle = \frac{1}{2}|\langle u \rangle|^2 + \int_0^\infty \overline{E}'(k_\ell)\,\mathrm{d}k_\ell$ and large-scale limit $\lim_{k_\ell \to 0^+} \mathcal{E}'(k_\ell) = \frac{1}{2}\langle |u|^2 \rangle$ for zero-mean fields (`integral_highPassSpectrum_Icc`, `tendsto_integral_highPassSpectrum`, `integral_Ioi_highPassSpectrum_eq`, `periodic_highPass_energy_conservation`, Eqs. 21–22, , ).
   - Spatial increments $\delta u(\mathbf{x};\mathbf{r}) = u(\mathbf{x}+\mathbf{r}) - u(\mathbf{x})$ (`fieldIncrement`, Eq. 24, ), representation of the high-pass filtered field as a local average of increments $u'_\ell(\mathbf{x}) = -\int G_\ell(-\mathbf{r})\,\delta u(\mathbf{x};\mathbf{r})\,\mathrm{d}^n\mathbf{r}$ (`highPassFilter_eq_neg_integral_increment`, Eq. 25, ), 2nd-order structure function $S_2(\mathbf{r}) = \langle |\delta u(\mathbf{x};\mathbf{r})|^2 \rangle$ (`structureFunction2`, Eq. 23, ), structure-function/autocorrelation energy identity (`structureFunction2_add_two_re_autocorrelation`, Footnote 1), periodic Parseval/Wiener–Khinchin expansion (`hasSum_structureFunction2_mFourierCoeff`), and the $1 < \alpha < 3$ scaling window of $S_2(r) = 2\int_0^\infty (1 - \cos(kr)) E(k)\,\mathrm{d}k$ (`spectralStructureFunction2_scaling_inertial`, `spectralStructureFunction2_scaling_steep`, `spectralStructureFunction2_saturation_shallow`).
   - Numerical simulation plots of the Johns Hopkins turbulence dataset and synthetic fields in Section 4 and Section 5 are empirical visualizations and are represented through their underlying analytical kernels, power-law spectra, and structure functions.

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Key Contents |
|:--- |:--- |:--- |
| Section 2, Eqs. (1)–(7), & Section 3.3 Eq. (18) | `Papers/arxiv_2412_11891/Defs.lean` | `periodicMean`, `fourierShellSpectrum`, `plancherel_shell_sum` (Eq. 4), `dilatedKernel`, `lowPassFilter` (Eq. 5), `highPassFilter` (Eq. 6), `lowPassSpectrum` (Eq. 7), `highPassSpectrum` (Eq. 18) |
| Section 3.1 & Section 3.2, Eqs. (8)–(17) | `Papers/arxiv_2412_11891/Kernels.lean` | `kernelFourier1D`, `HasRapidDecay1D`, `iteratedDeriv_kernelFourier1D_zero` (Eq. 10), `IsPthOrderKernel` (Eq. 11), `kernelRemainderPhi` (Eqs. 12–13), `topHatKernel` (Eq. 8), `gaussianKernel1D` / `gaussianKernelND` (Eq. 14), `multiGaussianP3Kernel` (Eqs. 15–17), `literal_gaussP3_second_moment_ne_zero` |
| Section 3.3 Eqs. (19)–(20) & Appendix A Eqs. (26)–(28) | `Papers/arxiv_2412_11891/Asymptotics.lean` | `highPassTransferFn`, `spectralHighPassSpectrum` (Eqs. 19, 26), `mFourierCoeff_torusHighPassFilter1D`, `highPassTermI` & `tendsto_highPassTermI_mul_rpow` (Eq. 27), `highPassTermII` & `highPassTermII_eq_rescale` (App. A), `highPassSpectrum_scaling_shallow` & `highPassSpectrum_scaling_steep` (Eqs. 20, 28) |
| Section 3.3 Eqs. (21)–(22), Section 5 Eqs. (23)–(24), & Section 6 Eq. (25) | `Papers/arxiv_2412_11891/EnergyAndIncrements.lean` | `integral_Ioi_highPassSpectrum_eq` & `periodic_highPass_energy_conservation` (Eqs. 21–22), `fieldIncrement` (Eq. 24), `highPassFilter_eq_neg_integral_increment` (Eq. 25), `structureFunction2` (Eq. 23), `hasSum_structureFunction2_mFourierCoeff`, `spectralStructureFunction2_scaling_inertial` / `_steep` / `_saturation_shallow` |
| Paper Umbrella | `Papers/arxiv_2412_11891.lean` | Public re-export of all modules for `arXiv:2412.11891v1` |
