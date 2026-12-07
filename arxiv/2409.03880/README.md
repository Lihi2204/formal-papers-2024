# Multi-color solitons and frequency combs in microresonators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified during formalization of *Multi-color solitons and frequency combs in microresonators* (`arXiv:2409.03880v1`). Items marked as formal counterexamples are proved in Lean against the paper's standing assumptions.

1. **Line 108, Eq. (2) (`eq:Eq02-LLE-thd`): secondary pump frequency `\omega_0` vs `\omega_-`**
   - **Printed**: `\sqrt{\kappa_-} E_- \exp(i\omega_0 t + i m_- \theta)`.
   - **Mathematical issue**: Transforming the secondary pump term `\sqrt{\kappa_-} \delta(m - m_-) E_- \exp(i\omega_- t)` from Eq. (1) (line 98) by `Eq. (3)` gives `\sqrt{\kappa_-} E_- \exp(i\omega_- t + i m_- \theta)`. Whenever `\omega_- \ne \omega_0`, `\kappa_- > 0`, and `E_- \ne 0`, evaluating at `t = \pi / (\omega_- - \omega_0)` flips the sign relative to Eq. (1) and prevents cancellation to `\exp(i\Delta\omega_- t + i\mu_- \theta)` in Eq. (4).
   - **Formal counterexample**: `Papers.arxiv_2409_03880.erratum_eq2_pumpFreqTypo_counterexample` (`Papers/arxiv_2409_03880/MultiPumpedLLE.lean`), which proves exact inequality under `P.pumpFreqMinus ≠ P.pumpFreq0`, `0 < P.couplingMinus`, `P.pumpAmpMinus ≠ 0`.
   - **Amended formula**: `\sqrt{\kappa_-} E_- \exp(i\omega_- t + i m_- \theta)` (used in `SatisfiesAzimuthalLLE`).

2. **Line 126: Fourier coefficient exponent sign and pump symbol mismatch**
   - **Printed**: `F_- = \sqrt{\kappa_1} E_1` (while Eq. (4) writes `F_1`) and `\bar{A}(\mu, t) = \int_{-\pi}^{\pi} \bar{a}(\theta, t) \exp(i\mu\theta)\,(d\theta / 2\pi)`.
   - **Mathematical issue**: Under the Fourier convention fixed in Eq. (3) (line 113, `X(m) = \int_{-\pi}^{\pi} a(\theta)\exp(-im\theta)\,(d\theta/2\pi)`), forward synthesis `\bar{a}(\theta, t) = \sum_\mu \bar{A}(\mu, t)\exp(i\mu\theta)` requires `\exp(-i\mu\theta)` inside the integral; using `\exp(+i\mu\theta)` recovers `\bar{A}(-\mu, t)` rather than `\bar{A}(\mu, t)` unless `|\bar{A}(\mu)|` is mode-symmetric. Also `F_1` in Eq. (4) refers to `F_- = \sqrt{\kappa_-} E_-`.
   - **Amended formula**: `\bar{A}(\mu, t) = \int_{-\pi}^{\pi} \bar{a}(\theta, t) \exp(-i\mu\theta)\,(d\theta/2\pi)` and `F_- = \sqrt{\kappa_-} E_-`.

3. **Line 144, following Eq. (6) (`eq:Eq06-LLE-final`): missing mode index `\mu` in co-moving transform**
   - **Printed**: `A(\mu, t) = \bar{A}(\mu, t) \exp(-i\omega_{\rm rep} t)`.
   - **Mathematical issue**: For `a(\phi, t) = \bar{a}(\phi - \omega_{\rm rep} t, t)` with `\phi = \theta + \omega_{\rm rep} t`, Haar translation invariance gives
     `A(\mu, t) = \int \bar{a}(\phi - \omega_{\rm rep} t, t) e^{-i\mu\phi} d\phi/(2\pi) = \bar{A}(\mu, t) \exp(-i\mu\omega_{\rm rep} t)`.
     Omitting `\mu` multiplies all modes by the `\mu`-independent phase `e^{-i\omega_{\rm rep} t}`, which violates `\sum_\mu A(\mu,t)e^{i\mu\phi} = a(\phi,t)` whenever `\mu \ne 1` and `\omega_{\rm rep} t \notin 2\pi\mathbb{Z}`.
   - **Formal proof**: `Papers.arxiv_2409_03880.comovingFrame_fourierCoeff_eq` (`Papers/arxiv_2409_03880/MultiPumpedLLE.lean`).
   - **Amended formula**: `A(\mu, t) = \bar{A}(\mu, t) \exp(-i\mu\omega_{\rm rep} t)`.

4. **Line 170, Eq. (8c) (`eq:8C-B+`): dispersive sum uses `B_-(\mu'', t)` instead of `B_+(\mu'', t)`**
   - **Printed**: `i \sum_{\mu''} [\beta \mu'' + D_{\rm int}(\mu'' - \mu_-)] B_-(\mu'', t) \exp(i\mu'' \phi)`.
   - **Mathematical issue**: Projecting the `e^{-i\delta_\omega t - i\mu_- \phi}` harmonic from Eq. (6) using the modal decomposition `A(\mu, t) = B_0(\mu, t) + B_-(\mu - \mu_-, t)e^{i\delta_\omega t} + B_+(\mu + \mu_-, t)e^{-i\delta_\omega t}` isolates `B_+(\mu'', t)` (where `\mu'' = \mu + \mu_-`), not the signal modes `B_-(\mu'', t)`.
   - **Formal proof**: `Papers.arxiv_2409_03880.threeWaveSystem_implies_mlle_upTo_cascade` (`Papers/arxiv_2409_03880/ThreeWaveEquations.lean`).
   - **Amended formula**: `i \sum_{\mu''} [\beta \mu'' + D_{\rm int}(\mu'' - \mu_-)] B_+(\mu'', t) \exp(i\mu'' \phi)`.

5. **Line 181, Section 3: swapped mode-shift signs in `B_-` and `B_+` energies**
   - **Printed**: compares `\langle |A(\mu, t)|^2 \rangle` to `|B_0(\mu, t)|^2`, `B_-(\mu + \mu_, t)|^2` (missing `|` and subscript `-`), and `|B_+(\mu - \mu_-, t)|^2`.
   - **Mathematical issue**: From Eq. (7), `B_-(\phi, t) e^{i\mu_-\phi}` contributes at mode `\mu` via `B_-(\mu - \mu_-, t)`, while `B_+(\phi, t) e^{-i\mu_-\phi}` contributes via `B_+(\mu + \mu_-, t)` (since `\mu' = \mu - \mu_-` and `\mu'' = \mu + \mu_-`). Swapping the shift signs evaluates at wrong mode indices whenever `|B_-(\mu - \mu_-)|^2 + |B_+(\mu + \mu_-)|^2 \ne |B_-(\mu + \mu_-)|^2 + |B_+(\mu - \mu_-)|^2`.
   - **Formal proof**: `Papers.arxiv_2409_03880.threeWaveCoeff_eq` and `Papers.arxiv_2409_03880.timeAverage_modalEnergy_eq_sum` (`Papers/arxiv_2409_03880/ThreeWaveEquations.lean`).
   - **Amended expression**: `|B_-(\mu - \mu_-, t)|^2` and `|B_+(\mu + \mu_-, t)|^2`.

6. **Line 200, Eq. (9) (`eq:Eq09-b--linear`): sign of Fourier exponent and missing `i` in dispersion sum**
   - **Printed**: `... + \sum_{\mu'} [\beta\mu' + D_{\rm int}(\mu' + \mu_-)] B_-(\mu', t)\exp(-i\mu'\phi) ...`.
   - **Mathematical issue**: Comparing with Eq. (8b) (line 165) and taking the forward Fourier series `b_-(\phi, t) = \sum_{\mu'} B_-(\mu', t)\exp(i\mu'\phi)`, the dispersive term carries prefactor `+i` and phase `\exp(+i\mu'\phi)`. The printed expression omits the imaginary unit `i` and flips the phase sign, turning dispersion into mode-dependent gain/loss when transformed to mode space.
   - **Formal proof**: `Papers.arxiv_2409_03880.linearizedSignalAzimuthal_to_mode` (`Papers/arxiv_2409_03880/SolitonOPO.lean`).
   - **Amended formula**: `+ i \sum_{\mu'} [\beta\mu' + D_{\rm int}(\mu' + \mu_-)] B_-(\mu', t)\exp(i\mu'\phi)`.

7. **Lines 207–208, Eq. (10) (`eq:Eq10-B--linear`): mode index `\mu` vs `\mu'` and `D_{\rm int}(\mu+\mu')`**
   - **Printed**: `\frac{d B_-(\mu, t)}{dt} = [-l/2 + i\alpha_- + i\beta\mu' + i D_{\rm int}(\mu + \mu')] B_-(\mu, t) - ...`.
   - **Mathematical issue**: Eq. (10) is the `\mu'`-th Fourier mode of Eq. (9) (which matches the Kerr convolution `B_-(\mu' + \sigma - \rho)` and pump `\delta(\mu')` on line 209). The left-hand side, multiplicative factor, and dispersion argument should read `B_-(\mu', t)` and `D_{\rm int}(\mu' + \mu_-)` (noting `D_{\rm int}(\mu' + \mu_-)` matches Eq. (8b) line 165).
   - **Amended formula**: `\frac{d B_-(\mu', t)}{dt} = [-l/2 + i\alpha_- + i\beta\mu' + i D_{\rm int}(\mu' + \mu_-)] B_-(\mu', t) - 2 i \gamma \sum_{\rho,\sigma} B_0(\rho) B_0^*(\sigma) B_-(\mu' + \sigma - \rho) + F_-\delta(\mu')`.

8. **Line 223, Eq. (12) (`eq:Eq12-B--SS`): conjugate typo `B_0^*(\mu')` vs `B_0(\mu')`**
   - **Printed**: `B_-(\mu') = 2\gamma(i l/2 + E_- + E_-' \mu')^{-1} [B_0^*(0) B_-(0) B_0^*(\mu') + B_0(0) B_-(0) B_0^*(-\mu')]`.
   - **Mathematical issue**: Solving steady state `\frac{d B_-(\mu', t)}{dt} = 0` directly from Eq. (11) (line 215, where the first bracketed term is `B_0^*(0,t) B_-(0,t) B_0(\mu', t)`) yields `B_0^*(0) B_-(0) B_0(\mu')`, not `B_0^*(\mu')`. Whenever `B_0^*(0) B_-(0) \ne 0` and `\operatorname{Im}(B_0(\mu')) \ne 0`, the printed conjugate yields the wrong complex phase and amplitude.
   - **Formal counterexample**: `Papers.arxiv_2409_03880.erratum_eq12_conjTypo_counterexample` (`Papers/arxiv_2409_03880/SolitonOPO.lean`), and steady-state derivation `steadyStateSignalSpectrum_eq`.
   - **Amended formula**: `B_-(\mu') = 2\gamma(i l/2 + E_- + E_-' \mu')^{-1} [B_0^*(0) B_-(0) B_0(\mu') + B_0(0) B_-(0) B_0^*(-\mu')]`.

9. **Line 229, Eq. (13) (`eq:Eq13-B+-SS`): factor-of-2 mismatch between Eq. (8c) (`-i\gamma b_0^2 b_-^*`) and Eq. (13) (`2\gamma ...`)**
   - **Printed**: `B_+(\mu'') = 2\gamma(i l/2 + E_+ + E_+' \mu'')^{-1} B_0(0) B_-^*(0) B_0(\mu'')`.
   - **Mathematical issue**: In Eq. (8c) (line 172), the four-wave-mixing source term for `b_+` is `-i\gamma b_0^2(\phi, t) b_-^*(\phi, t)`, whose triple convolution at `\mu''` retaining the dominant `B_-^*(0)` and one `B_0(0)` factor is
     `-i\gamma [B_0(0) B_-^*(0) B_0(\mu'') + B_0(\mu'') B_-^*(0) B_0(0)] = -2 i \gamma B_0(0) B_-^*(0) B_0(\mu'')` for `\mu'' \ne 0`, giving the factor `2\gamma` in Eq. (13); however, for `\mu'' = 0` the two terms `(0, 0)` and `(0, 0)` coincide and contribute only `-i\gamma B_0^2(0) B_-^*(0)` (factor `\gamma`, not `2\gamma`).
   - **Formalization note**: `SatisfiesSimplifiedIdlerMode` and `steadyStateIdlerSpectrum_eq` (`Papers/arxiv_2409_03880/SolitonOPO.lean`) capture the `2\gamma` form printed in Eq. (13) explicitly (which is exact for `\mu'' \ne 0`).

## Source & Attribution

- **Title**: *Multi-color solitons and frequency combs in microresonators*
- **Author(s)**: Curtis R. Menyuk, Pradyoth Shandilya, Logan Courtright, Grégory Moille, Kartik Srinivasan
- **Copyright**: Copyright © 2024 Curtis R. Menyuk, Pradyoth Shandilya, Logan Courtright, Grégory Moille, Kartik Srinivasan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03880 (`arXiv:2409.03880v1`); arXiv physics.optics (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2409_03880.lean`: top-level public umbrella importing all paper modules.
- `Papers/arxiv_2409_03880/FourierKerr.lean`: azimuthal Fourier analysis on `AddCircle (2 * π)` (`CavityAngle`), translation and carrier-modulation identities, and the triple-product Kerr convolution theorem (`Eq. (3)`).
- `Papers/arxiv_2409_03880/MultiPumpedLLE.lean`: `MicroresonatorParams` and exact equivalences from the mode-domain dual-pumped LLE (`Eq. (1)`) to the azimuthal LLE (`Eq. (2)`), primary-pump rotating frame (`Eq. (4)`), dispersion-expanded rotating frame (`Eq. (5)`), and co-moving multi-pumped LLE (`Eq. (6)`), plus an explicit counterexample (`erratum_eq2_pumpFreqTypo_counterexample`) for the typographical `\exp(i\omega_0 t + i m_- \theta)` slip in `Eq. (2)`.
- `Papers/arxiv_2409_03880/ThreeWaveEquations.lean`: three-wave ansatz (`Eq. (7)`), modal Fourier decomposition, exact 7-harmonic Kerr splitting isolating the four-wave-mixing cascade terms, coupled three-wave PDE system (`Eqs. (8a)–(8c)`), interleaved carrier-envelope offset frequency relations, and time-averaged modal energy additivity over one beat period `T_beat = 2π / |δ_ω|`.
- `Papers/arxiv_2409_03880/SolitonOPO.lean`: linearized azimuthal and mode-domain signal equations (`Eqs. (9)–(10)`), dominant-pump reduction (`Eq. (11)`), steady-state soliton-OPO signal and idler spectra (`Eqs. (12)–(13)`), Lorentzian power spectra and peak conditions `μ' = -E_- / E_-'` and `μ'' = -E_+ / E_+'`, an explicit conjugation counterexample (`erratum_eq12_conjTypo_counterexample`) for `Eq. (12)`, and a joint non-vacuous physical instantiation (`nonVacuous_threeWave_instantiation`).

## Mathematical Scope

All definitions, equations, derivations, and counterexamples in Sections 1–3 of `arXiv:2409.03880v1` are formalized inside `namespace Papers.arxiv_2409_03880` using canonical Mathlib carriers (`AddCircle (2 * Real.pi)`, `fourier`, `fourierCoeff`, `HasDerivAt`, `intervalIntegral`, `Complex`, `Real`, `ℤ`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Figures 1–5 illustrate numerical simulations, dispersion data, and power spectral densities of the analytical equations; their underlying analytical identities (interleaved CEO offsets, equal-and-opposite frequency shifts, modal energy additivity, and steady-state Lorentzian OPO spectra) are proved analytically across `ThreeWaveEquations.lean` and `SolitonOPO.lean`.
