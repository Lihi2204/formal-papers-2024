# Unidirectional Pulses: Relatively Undistorted Quasi-Spherical Waves, Fourier–Bessel Integrals, and Plane-Wave Decompositions (`arXiv:2403.09694v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following formalization notes and statement discrepancies pertain to the compiled LaTeX source `main.tex` of Alexandr B. Plachenov and Aleksei P. Kiselev, *Unidirectional pulses: relatively undistorted quasi-spherical waves, Fourier-Bessel integrals, and plane-waves decompositions* (`arXiv:2403.09694v3`). Each entry is accompanied by a machine-checked Lean 4 counterexample on genuine objects satisfying the source's standing assumptions, together with the corresponding sharp statement proved under standard Lean axioms.

---

### 1. Section 1, Lines 134–135: Sign Discrepancy in Identifying `\eqref{IS}` with `\eqref{RNDW}`

- **Source location (`arXiv:2403.09694v3`)**: `main.tex`, Section 1, lines 134–135.
- **Note**:
  Section 1 writes that the partial-fraction splash pulse `\eqref{IS}` ($u_{\mathrm{IS}} = \frac{1}{S(S - z_*)}$, line 81) is a special case of the quasi-spherical wave `\eqref{RNDW}` ($u = \frac{f(\theta)}{S}$, line 107) when $f(\theta) = -\frac{1}{\theta + i(b - \zeta)}$. Because $\theta = S - z - ib$ (`\eqref{thetaqsph}`, line 111) and $z_* = z + i\zeta$ (`\eqref{**}`, line 88), we have $\theta + i(b - \zeta) = S - z_*$, so substituting $f(\theta) = -\frac{1}{\theta + i(b - \zeta)}$ directly into `\eqref{RNDW}` yields
  $$\frac{f(\theta)}{S} = -\frac{1}{S(S - z_*)} = -u_{\mathrm{IS}}$$
  rather than $+u_{\mathrm{IS}}$ (equivalently, $u_{\mathrm{IS}} = \frac{f(\theta)}{S}$ holds with $f(\theta) = +\frac{1}{\theta + i(b - \zeta)}$).
- **Counterexample (`QuasiSphericalWave.lean`, `Papers.arxiv_2403_09694.splashPulse_sign_counterexample`)**:
  For $c = 1$, $\tau = 1$ ($b = c\tau = 1$), $\zeta = 0$ ($\zeta < c\tau$), $t = 0$, and $\mathbf{R} = \mathbf{0}$, we have $S(0, \mathbf{0}) = i$, $z_* = 0$, and $\theta(0, \mathbf{0}) = 0$, so `splashPulsePartialFraction 1 1 0 0 0` evaluates to $1 / (i \cdot i) = -1$, whereas substituting $f(\theta) = -1 / (\theta + i(b - \zeta))$ directly into `quasiSphericalWave` yields $f(0) / S(0, \mathbf{0}) = (-1/i) / i = 1 \ne -1$.
- **Amended statements (`QuasiSphericalWave.lean` & `MainEquivalence.lean`)**:
  - `Papers.arxiv_2403_09694.splashPulsePartialFraction_eq_quasiSphericalWave`: proves $u_{\mathrm{IS}}(t, \mathbf{R}) = -f(\theta)/S$ for $f(\theta) = -1 / (\theta + i(c\tau - \zeta))$.
  - `Papers.arxiv_2403_09694.splashPulse_eq_fourierBesselIntegral`: incorporates the matching minus sign in the Fourier–Bessel representation of `splashPulsePartialFraction`.

---

### 2. Section 3.2, Equation `\eqref{Fourier3D}`: Axial Imaginary Shift $z + i\zeta$ vs. $z + ib$

- **Source location (`arXiv:2403.09694v3`)**: `main.tex`, Section 3.2, equation `\eqref{Fourier3D}`, lines 315–319.
- **Note**:
  In Section 3.2, the spherical monochromatic integral `\eqref{uk}` (line 294) and the iterated Cartesian Fourier integral `\eqref{Fourier}` (line 307) both contain the axial phase factor $k_z (z + ib)$ with $b = c\tau > 0$:
  $$u = -\frac{i}{2\pi} \int_0^\infty \hat{f}(k_z)\, dk_z \int_{-\infty}^\infty dk_x \int_{-\infty}^\infty dk_y\, \frac{e^{i[k(ct + ib) - k_z(z + ib) - k_x x - k_y y]}}{k}.$$
  When rewriting `\eqref{Fourier}` as a single 3D integral over $\mathbb{R}^3$ via the Heaviside step function $H(k_z)$, equation `\eqref{Fourier3D}` (line 318) prints $k_z(z + i\zeta)$ in place of $k_z(z + ib)$:
  $$u = -\frac{i}{2\pi} \iiint_{\mathbb{R}^3} H(k_z) \hat{f}(k_z) \frac{e^{i[k(ct + ib) - k_z(z + i\zeta) - k_x x - k_y y]}}{k}\, d^3\mathbf{k}.$$
  Here $\zeta$ is the independent splash-pulse parameter introduced earlier in `\eqref{**}` (line 88, $\zeta < c\tau = b$), whereas a general quasi-spherical wave `\eqref{RNDW}` depends only on $b = c\tau$. Replacing $z + ib$ by $z + i\zeta$ multiplies each spectral mode $\hat{f}(k_z)$ by $e^{k_z(\zeta - b)} \ne 1$ whenever $\zeta \ne b$, so the resulting integral does not equal $u(t, \mathbf{R})$ (and fails to converge on $\mathbb{R}^3$ for general $\hat{f} \in L^1(0, \infty)$ when $\zeta > b$).
- **Counterexample (`MonochromaticDecomp.lean`, `Papers.arxiv_2403_09694.cartesianFourier3DPrinted_counterexample`)**:
  For $\hat{f}(\kappa) = e^{-\kappa}$ ($f(\theta) = \int_0^\infty e^{-\kappa + i\kappa\theta}\, d\kappa$), $c = 1$, $\tau = 1$ ($b = c\tau = 1$), $\zeta = 0$, $t = 0$, and $\mathbf{R} = \mathbf{0}$, the quasi-spherical wave evaluates to $u(0, \mathbf{0}) = f(0)/S(0, \mathbf{0}) = 1/i = -i$, whereas the printed integral `cartesianFourier3DPrinted fHat 1 0 1 0 0` with $z + i\zeta = 0$ evaluates to $-i/2 \ne -i$.
- **Amended statements (`PlaneWaveDecomp.lean` & `MonochromaticDecomp.lean`)**:
  - `Papers.arxiv_2403_09694.cartesianFourier3D` uses the consistent axial shift $z + ib$ in the exponent, and `Papers.arxiv_2403_09694.cartesianFourier3D_eq_cartesianFourier2D` proves that for all $b > 0$ and $\hat{f} \in L^1(0, \infty)$, `cartesianFourier3D fHat b c t R = cartesianFourier2D fHat b c t R = quasiSphericalWave (laplaceWaveform fHat) c τ t R`.

## Source & Attribution

- **Title**: *Unidirectional pulses: relatively undistorted quasi-spherical waves, Fourier-Bessel integrals, and plane-waves decompositions*
- **Author(s)**: Alexandr B. Plachenov, Aleksei. P. Kiselev
- **Copyright**: Copyright © 2024 Alexandr B. Plachenov, Aleksei. P. Kiselev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09694 (`arXiv:2403.09694v3`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

- **Root umbrella**: `Papers/arxiv_2403_09694.lean` (`Papers.arxiv_2403_09694`)
- **Axiom scope**: Complete, `sorry`-free formalization of Sections 1–4 of `arXiv:2403.09694v3` (`main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib` and `PaperLib` (`PaperLib.Analysis.SpecialFunctions.Bessel`), with zero extra axioms and zero `sorry`s.

## Mathematical Highlights

1. **Quasi-Spherical Relatively Undistorted Waves (`QuasiSphericalWave.lean`, Section 1)**:
   - Formalizes the 3D homogeneous wave operator `waveOperator` (`\eqref{we}`), the globally smooth analytic branch $S(t, \mathbf{R}) = i\sqrt{\rho^2 - c^2(t + i\tau)^2}$ (`quasiSphericalS`, `\eqref{S}`) satisfying $S|_{x=y=0} = c(t + i\tau)$ and $\mathrm{Im}\,S \ge c\tau > 0$ (`im_quasiSphericalS_ge`), the quasi-spherical phase $\theta = S - z - ib$ (`quasiSphericalPhase`, `\eqref{thetaqsph}`) with $\mathrm{Im}\,\theta \ge 0$, and quasi-spherical waves $u = f(\theta)/S$ (`quasiSphericalWave`, `\eqref{RNDW}`).
   - Proves that every quasi-spherical wave generated by a waveform $f$ holomorphic on an open neighborhood of $\{w \in \mathbb{C} \mid 0 \le \mathrm{Im}\,w\}$ satisfies the 3D wave equation identically (`waveOperator_quasiSphericalWave`).
   - Identifies the non-singular partial-fraction splash pulse $u_{\mathrm{IS}} = 1/(S(S - z_*))$ (`splashPulsePartialFraction`, `\eqref{IS}`, $\zeta < c\tau$) with a quasi-spherical wave (`splashPulsePartialFraction_eq_quasiSphericalWave`) and verifies the complex coordinate replacement $z \mapsto i(ct + ib)$, $ct \mapsto i(z + ib)$ (`complexReplacement_spherical_to_quasiSpherical`, `\eqref{ctzb}`).
2. **Far-Field Asymptotics & Unidirectionality (`Asymptotics.lean`, Section 2 & Section 3.1)**:
   - Computes the large-time far-field limits $\lim_{t \to +\infty} ct\,u(t, (ct+s)\mathbf{n})$ along co-moving rays $\mathbf{R} = (ct + s)\mathbf{n}$ (`\eqref{s}`): backward vanishing $F(s, \mathbf{n}) = 0$ for $\cos\chi < 0$ (`tendsto_farField_obtuse`, `\eqref{<0}`), forward radiation pattern $F(s, \mathbf{n}) = (\cos\chi)^{-1} f((-s + ib(1 - \cos\chi))/\cos\chi)$ for $\cos\chi > 0$ (`tendsto_farField_acute`), and equatorial limit $L / (2(ib - s))$ for $\cos\chi = 0$ (`tendsto_farField_equator`).
   - Formalizes the unified Heaviside radiation pattern `quasiSphericalRadiationPattern` (`\eqref{FSo}`), its $s$-derivative `deriv_quasiSphericalRadiationPattern` (`\eqref{'}`), and Lekner's waveform $f(\theta) = \exp(iK\theta)/(\theta + ib)$ with Gaussian-type angular decay (`norm_quasiSphericalRadiationPattern_lekner_le`).
3. **Plane-Wave & Weyl Decompositions (`PlaneWaveDecomp.lean`, `WeylPlaneWaveDecomp.lean`, `MonochromaticDecomp.lean`, Sections 3.1–3.2)**:
   - Proves equivalence of the full unit-sphere Blagoveshchenskii–Moses–Prosser integral `\eqref{plane}` with the forward-hemisphere non-stationary plane-wave integral `\eqref{uF1}` (`bmpSphereIntegral_eq_nonstationaryPlaneWaveIntegral`).
   - Proves the 2D Weyl / Sommerfeld plane-wave identity `quasiSphericalExponentialMode_eq_weyl2D` for exponential modes $e^{i\kappa\theta}/S$ via real and complex Schwinger proper-time Gaussian integrals, 2D Gaussian Fourier transforms, and analytic continuation on the upper half-plane.
   - Establishes equality of `quasiSphericalWave (laplaceWaveform fHat)` (`\eqref{RNDW}`), `nonstationaryPlaneWaveIntegral` (`\eqref{uF1}`), `sphericalMonochromaticIntegral` (`\eqref{uk}`), `cartesianFourier2D` (`\eqref{Fourier}`), and `cartesianFourier3D` (`\eqref{Fourier3D}` with $z + ib$), and provides a counterexample (`cartesianFourier3DPrinted_counterexample`) for the printed $z + i\zeta$ exponent in `\eqref{Fourier3D}`.
4. **Fourier–Bessel Representation & Unified Equivalence (`FourierBesselDecomp.lean`, `MainEquivalence.lean`, Section 3.3 & Section 4)**:
   - Evaluates the azimuthal integral $(2\pi)^{-1} \int_{-\pi}^{\pi} e^{-im\cos(\phi-\varphi)}\, d\phi = J_0(m)$ (`integral_cexp_neg_I_mul_cos_sub_eq_besselJ0`) using `PaperLib.Analysis.SpecialFunctions.Bessel` and proves equivalence across `sphericalMonochromaticIntegral` (`\eqref{uk}`), `sphericalBesselIntegral`, `cylindricalWaveIntegral` (`\eqref{cyl}`), and `fourierBesselIntegral` (`\eqref{FouBess}`) with weight $A(k_z, \omega) = -\frac{i}{c} e^{-(\omega/c - k_z) b} \hat{f}(k_z)$ (eq. (25)).
   - Unites all seven representations in `quasiSphericalWave_all_representations` and instantiates the splash pulse in `splashPulse_eq_fourierBesselIntegral`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`, `arXiv:2403.09694v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, `\eqref{we}` (lines 56–58) | `QuasiSphericalWave.lean` | `waveOperator` |
| Sec. 1, `\eqref{IS}`–`\eqref{**}` (lines 80–95) | `QuasiSphericalWave.lean` | `quasiSphericalS`, `im_quasiSphericalS_ge`, `splashPulsePartialFraction`, `splashPulsePartialFraction_denom_ne_zero`, `splashPulsePartialFraction_eq_quasiSphericalWave` |
| Sec. 1, `\eqref{RNDW}`–`\eqref{thetaqsph}` (lines 106–115) | `QuasiSphericalWave.lean` | `quasiSphericalPhase`, `im_quasiSphericalPhase_nonneg`, `quasiSphericalWave`, `waveOperator_quasiSphericalWave` |
| Sec. 1, `\eqref{sph}`, `\eqref{ctzb}` (lines 121–132) | `QuasiSphericalWave.lean` | `complexReplacement_spherical_to_quasiSpherical` |
| Sec. 2.1–2.2, `\eqref{s}`, `\eqref{F(s,n)}`, `\eqref{<0}`, `\eqref{FSo}` (lines 154–245) | `Asymptotics.lean` | `coMovingPos`, `tendsto_quasiSphericalS_div_ct`, `tendsto_farField_obtuse`, `tendsto_farField_acute`, `tendsto_farField_equator`, `quasiSphericalRadiationPattern` |
| Sec. 2.3, Lekner waveform (lines 251–254) | `Asymptotics.lean` | `leknerWaveform`, `differentiableOn_leknerWaveform`, `norm_mul_leknerWaveform_le_one`, `norm_quasiSphericalRadiationPattern_lekner_le` |
| Sec. 3.1, `\eqref{'}`, `\eqref{plane}`, `\eqref{uF1}` (lines 182–190, 263–277) | `Asymptotics.lean`, `PlaneWaveDecomp.lean`, `MonochromaticDecomp.lean` | `deriv_quasiSphericalRadiationPattern`, `nonstationaryPlaneWaveIntegral`, `bmpPlaneWaveIntegrand`, `bmpSphereIntegral`, `bmpSphereIntegral_eq_nonstationaryPlaneWaveIntegral` |
| Sec. 3.2, `\eqref{uk}`, `\eqref{Fourier}`, `\eqref{Fourier3D}` (lines 281–321) | `PlaneWaveDecomp.lean`, `WeylPlaneWaveDecomp.lean`, `MonochromaticDecomp.lean` | `quasiSphericalExponentialMode_eq_weyl2D`, `laplaceWaveform`, `quasiSphericalWave_laplaceWaveform_eq_cartesianFourier2D`, `cartesianFourier3D_eq_cartesianFourier2D`, `sphericalMonochromaticIntegral_eq_cartesianFourier2D`, `nonstationaryPlaneWaveIntegral_laplaceWaveform_eq_sphericalMonochromatic` |
| Sec. 3.3 & Sec. 1, `\eqref{FouBess}`, `\eqref{cyl}`, eq. (25) (lines 73–76, 324–346) | `FourierBesselDecomp.lean`, `MainEquivalence.lean` | `integral_cexp_neg_I_mul_cos_sub_eq_besselJ0`, `sphericalBesselIntegral`, `cylindricalWaveIntegral`, `fourierBesselIntegral`, `fourierBesselWeight`, `sphericalMonochromaticIntegral_eq_sphericalBesselIntegral`, `sphericalBesselIntegral_eq_cylindricalWaveIntegral`, `cylindricalWaveIntegral_eq_fourierBesselIntegral`, `quasiSphericalWave_all_representations`, `splashPulse_eq_fourierBesselIntegral` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2403_09694/QuasiSphericalWave.lean` | 947 |
| `Papers/arxiv_2403_09694/Asymptotics.lean` | 857 |
| `Papers/arxiv_2403_09694/PlaneWaveDecomp.lean` | 738 |
| `Papers/arxiv_2403_09694/WeylPlaneWaveDecomp.lean` | 806 |
| `Papers/arxiv_2403_09694/MonochromaticDecomp.lean` | 1,488 |
| `Papers/arxiv_2403_09694/FourierBesselDecomp.lean` | 1,123 |
| `Papers/arxiv_2403_09694/MainEquivalence.lean` | 214 |
| `Papers/arxiv_2403_09694.lean` | 99 |
| **Total (`Papers/arxiv-2403.09694*`)** | **6,272** |
