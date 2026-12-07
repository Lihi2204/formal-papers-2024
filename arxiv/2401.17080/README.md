# Formalization of `arXiv:2401.17080v2`: Galbrun's Equation Green's Tensors & Absorbing Boundary Conditions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical and typographical discrepancies observed in the compiled LaTeX source of Ha Pham, Florian Faucher, Damien Fournier, Hélène Barucq, and Laurent Gizon, *Assembling algorithm for Green's tensors and absorbing boundary conditions for Galbrun's equation in radial symmetry* (`arXiv:2401.17080v2`). For each item below, the formalization provides both a compiling counterexample on a genuine `SolarBackground` model (using only standard Lean axioms) and the amended theorem.

1. **Spurious $r^2$ factor in $\hat{q}_3$ for $\ell = 0$ (`sections/3.forward.tex`, lines 151–156, display after `coeffq::def`)**:
   The compiled $\ell = 0$ formula prints
   $$r^2 \hat{q}_3 = -k_0^2 + \frac{\phi_0''}{c_0^2} + \frac{2}{r^2} + 2\left(\frac{\alpha_{\gamma p_0}}{r} - \frac{\alpha_{p_0}}{\gamma r}\right),$$
   whereas consistency with $\mathfrak{L}_0 = \hat{q}_1 (r\partial_r)^2 + \hat{q}_2 r\partial_r + \hat{q}_3$ (where $\hat{q}_1 = -1/r^2$ and $\hat{q}_2 = \alpha_{\gamma p_0}/r - 1/r^2$) and with the regularized coefficient $q_3 = r^2 \hat{q}_3$ in Section 3.4 requires $\hat{q}_3$ without the leading $r^2$ factor on the left-hand side.
   - *Counterexample*: `Papers.arxiv_2401_17080.errata_qHat3_zero_spurious_r_sq` (`OdeAndErrata.lean`) shows on `canonicalSolarBackground` at $(\omega, \ell, r) = (1, 0, 2)$ that dividing the printed RHS by $r^2$ violates the Liouville conjugation identity for $u \equiv 1$.
   - *Repaired formalization*: `SolarBackground.qHat3` (`ModalODE.lean`), `SolarBackground.qReg3_zero` (`AsymptoticsAndFirstOrder.lean`), and `SolarBackground.Lorigin_mul_liouvilleFactor_of_pos`.

2. **Sign discrepancy on the right-hand side of `conjmodalODErhs` (`sections/3.forward.tex`, line 224, Eq. `conjmodalODErhs`)**:
   The compiled equivalence prints
   $$\left(-\partial_r^2 + V_\ell(r)\right)\tilde{a}_\ell^m = -\frac{\mathsf{F}_\ell}{\mathfrak{I}_\ell \mathsf{F}_0} \mathfrak{f}_\ell^m,$$
   with $\tilde{a}_\ell^m = a_\ell^m / \mathfrak{I}_\ell$ and $\hat{q}_1 (r\partial_r)^2 = -(\mathsf{F}_0 / \mathsf{F}_\ell) \partial_r^2 + \dots$; because the leading coefficient of $-\partial_r^2$ has opposite sign to $\hat{q}_1 = -\mathsf{F}_0 / (r^2 \mathsf{F}_\ell)$ (or equivalently $\tilde{q}_1 = -\mathsf{F}_0 / \mathsf{F}_\ell$), the conjugated right-hand side carries a plus sign:
   $$\left(-\partial_r^2 + V_\ell(r)\right)\tilde{a}_\ell^m = +\frac{\mathsf{F}_\ell}{\mathfrak{I}_\ell \mathsf{F}_0} \mathfrak{f}_\ell^m.$$
   - *Counterexample*: `Papers.arxiv_2401_17080.errata_conjmodalODErhs_sign` (`OdeAndErrata.lean`) constructs $\tilde{u}(r) = (r - 2)^2 / 2$ at $(\omega, \ell, r) = (1, 2, 2)$ on `canonicalSolarBackground` where $\mathcal{L}_2 \tilde{u}(2) = +(\mathsf{F}_2 / (\mathfrak{I}_2 \mathsf{F}_0)) \mathfrak{L}_2(\mathfrak{I}_2 \tilde{u})(2) = -1 \ne +1$.
   - *Repaired formalization*: `SolarBackground.Lorigin_eq_iff_Lconjug_eq` and `SolarBackground.Lorigin_eq_iff_Lconjug_eq_of_pos` (`ModalODE.lean`).

3. **Missing tilde on the conjugated unknown in `eq:rbc-equivalent:origin-conj` (`sections/3.forward.tex`, line 1487, Eq. `eq:rbc-equivalent:origin-conj`)**:
   For $u = \mathfrak{I}_\ell \tilde{u}$, the compiled display writes $u' = \mathcal{Z}_{\mathrm{abc}} u$ on the left-hand side instead of $\tilde{u}' = \mathcal{Z}_{\mathrm{abc}} \tilde{u}$, even though $\mathcal{N}_{\mathrm{abc}} := \mathcal{Z}_{\mathrm{abc}} \mathfrak{I}_\ell + \mathfrak{I}_\ell'$ differentiates the product $u = \mathfrak{I}_\ell \tilde{u}$:
   $$\tilde{u}' = \mathcal{Z}_{\mathrm{abc}} \tilde{u} \iff \mathfrak{I}_\ell r u' = r \mathcal{N}_{\mathrm{abc}} u.$$
   - *Counterexample*: `Papers.arxiv_2401_17080.errata_abc_conjugation_missing_tilde` (`OdeAndErrata.lean`) exhibits $u(t) = \exp(\mathcal{Z}_{\mathrm{NL},0}(6)(t - 6))$ on `canonicalSolarBackground` at $(\omega, \ell, r) = (100, 0, 6)$, satisfying $u'(6) = \mathcal{Z}_{\mathrm{NL},0}(6) u(6)$ while violating $\mathfrak{I}_0(6) \cdot 6 u'(6) = 6 \mathcal{N}_{\mathrm{abc}}(6) u(6)$ because $\mathfrak{I}_0'(6) \ne 0$.
   - *Repaired formalization*: `SolarBackground.abc_conjugation_iff` and `SolarBackground.abc_firstOrder_bc_iff` (`AsymptoticsAndFirstOrder.lean`).

4. **Complex square-root polar exponent and branch-cut domain (`sections/3.forward.tex`, lines 1724–1727, Eq. `sqrt::def`, and line 1867 after Eq. `NLBC::def`)**:
   - *Part (a)*: Eq. `sqrt::def` prints $\sqrt{z} = |z| e^{\mathrm{i}\tilde{\Theta}(z)/2}$ and $(z)^{1/2} = |z| e^{\mathrm{i}\Theta(z)/2}$, omitting the exponent $1/2$ on $|z|$.
   - *Part (b)*: Line 1867 asserts $\mathrm{Im}\,\sqrt{z} > 0$ for all $z \in \mathbb{C} \setminus \{0\}$, which fails on the branch cut $(0, \infty)$ where $\tilde{\Theta}(z) = 0$ and $\sqrt{z} = \sqrt{\mathrm{Re}\,z} \in \mathbb{R}$. The sharp locus of positivity is $\mathbb{C} \setminus [0, \infty)$.
   - *Counterexamples*: `Papers.arxiv_2401_17080.errata_sqrt_polar_modulus_missing_half` (at $z = 4\mathrm{i}$) and `errata_im_sqrtUpper_not_pos_on_pos_real` (at $z = 4$, paired with sharpness on $\mathbb{C} \setminus [0, \infty)$) in `OdeAndErrata.lean`.
   - *Repaired formalization*: `sqrtUpper`, `sqrtPrincipal`, and `im_sqrtUpper_pos` (`AbsorbingBC.lean`).

5. **Formula for $\mathrm{Im}\,\mathsf{k}_{\mathrm{a}}^2$ (`sections/3.forward.tex`, line 1752, Eq. `signatt::def`)**:
   The compiled line prints $\mathrm{Im}\,\mathsf{k}_{\mathrm{a}}^2 = 2\mathrm{i}\omega\Gamma > 0$. By Eqs. `eq:sigma-and-k0`, `specialfeaturesatmo`, and `eq:atmospheric-quantities-k-eta`, $\mathsf{k}_{\mathrm{a}}^2 = R_{\mathrm{S}}^2 (\omega^2 + 2\mathrm{i}\omega\Gamma_{\mathrm{a}}(\omega)) / c_{\mathrm{a}}^2 - \alpha_{\mathrm{a}}^2 / 4$, whose real-valued imaginary part is
   $$\mathrm{Im}\,\mathsf{k}_{\mathrm{a}}^2 = \frac{2 R_{\mathrm{S}}^2 \omega \Gamma_{\mathrm{a}}(\omega)}{c_{\mathrm{a}}^2}.$$
   - *Counterexample*: `Papers.arxiv_2401_17080.errata_im_ksfAtmoSq_formula` (`OdeAndErrata.lean`) shows on `canonicalSolarBackground` ($c_{\mathrm{a}}^2 = 3/20$, $R_{\mathrm{S}} = 1$, $\Gamma_{\mathrm{a}}(1) = 1$) at $\omega = 1$ that $\mathrm{Im}\,\mathsf{k}_{\mathrm{a}}^2 = 40/3 \ne 2\mathrm{i}$ and $\ne 2$.
   - *Repaired formalization*: `SolarBackground.im_ksfAtmoSq_eq` (`AbsorbingBC.lean`).

6. **Solar-radius power $R_{\mathrm{S}}^4$ and source-depth factor $r_s^2$ in the modal power spectrum (`sections/4.numerics_02_spectrum.tex`, lines 67–83, display before `synPS` and Eq. `synPS`)**:
   From Eq. `aGPPB`, $a_\ell^m(r) = R_{\mathrm{S}}^2 \int_0^\infty G_\ell^{\mathrm{PP}}(r, s) f_\ell^m(s) s^2\,\mathrm{d}s + R_{\mathrm{S}}^2 \int_0^\infty G_\ell^{\mathrm{PB}}(r, s) g_\ell^m(s) s^2\,\mathrm{d}s$. Taking $\mathcal{P}_\ell^m = \mathbb{E}[|\psi_\ell^m|^2]$ with $\psi_\ell^m = -\mathrm{i}\omega a_\ell^m$ squares the prefactor $R_{\mathrm{S}}^2$ to $R_{\mathrm{S}}^4$ (not $R_{\mathrm{S}}^2$ as printed on lines 68–69). Moreover, substituting $\mathbb{E}[\overline{f_\ell^m(s)} f_\ell^m(s')] = \frac{1}{s^2}\delta(s - s')\delta(s - r_s)$ against the measure $s^2 (s')^2\,\mathrm{d}s\,\mathrm{d}s'$ leaves one factor $r_s^2$:
   $$\mathcal{P}_\ell^m(r_{\mathrm{obs}}) = \omega^2 R_{\mathrm{S}}^4 r_s^2 \lvert G_\ell^{\mathrm{PP}}(r_{\mathrm{obs}}, r_s)\rvert^2,$$
   reducing to $\omega^2 R_{\mathrm{S}}^2 \lvert G_\ell^{\mathrm{PP}}(r_{\mathrm{obs}}, 1)\rvert^2$ only when $R_{\mathrm{S}} = 1$ and $r_s = 1$.
   - *Counterexample*: `Papers.arxiv_2401_17080.errata_powerSpectrum_Rsun4_and_rsSq` (`PowerSpectrum.lean`) constructs the self-gravitating $R_{\mathrm{S}} = 2$ background `scaledCanonicalSolarBackground` ($G = (16\pi)^{-1} > 0$) with $(\omega, \ell, r_{\mathrm{obs}}, r_s) = (1, 1, 2, 2)$ and `(Bool, Measure.dirac true)`, showing $G_1^{\mathrm{PP}}(2, 2) \ne 0$ and verifying $\mathcal{P}_1^m(2) = \omega^2 R_{\mathrm{S}}^4 r_s^2 |G_1^{\mathrm{PP}}(2, 2)|^2$ while strictly differing from $\omega^2 R_{\mathrm{S}}^2 |G_1^{\mathrm{PP}}|^2$, $\omega^2 R_{\mathrm{S}}^4 |G_1^{\mathrm{PP}}|^2$, and $\omega^2 R_{\mathrm{S}}^2 r_s^2 |G_1^{\mathrm{PP}}|^2$.
   - *Repaired formalization*: `SolarBackground.modalPowerSpectrum_uncorrelated_sources`, `SolarBackground.modalPowerSpectrum_singleDepth`, and `SolarBackground.modalPowerSpectrum_singleDepth_unit_surface` (`PowerSpectrum.lean`).

## Source & Attribution

- **Title**: *Assembling algorithm for Green's tensors and absorbing boundary conditions for Galbrun's equation in radial symmetry*
- **Author(s)**: Ha Pham, Florian Faucher, Damien Fournier, Hélène Barucq, Laurent Gizon
- **Copyright**: Copyright © 2024 Ha Pham, Florian Faucher, Damien Fournier, Hélène Barucq, Laurent Gizon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.17080 (`arXiv:2401.17080v2`); arXiv astro-ph.SR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

Formalizes the mathematical definitions, identities, asymptotic limits, distributional and integral representations, Green's-tensor assembling algorithm, absorbing boundary conditions (ABCs), and helioseismic power-spectrum derivations of `arXiv:2401.17080v2` across 11 Lean 4 modules (exported by [`Papers/arxiv_2401_17080.lean`](Papers/arxiv_2401_17080/)).

- **Axioms**: Every theorem in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero `sorry`, and zero external megatheorems.
- **Canonical carriers reused**:
  - `Mathlib.Analysis.Distribution.Distribution` (`𝓓'(Ioi0, ℂ)`) together with `TauCeti.Analysis.Distribution.{ComplexPairing,SmulLeft,LineDeriv}` for radial distributional derivatives, multiplication by smooth weights, Dirac distributions, and modal solution pairings.
  - `PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.{Harmonics,Orthogonality}` for scalar spherical harmonics and $L^2(\mathbb{S}^2)$ inner-product extraction of line-of-sight modes.
  - `TauCeti.Analysis.ODE.DysonSeries` (`TauCeti.dysonSeriesLeft`) for global $C^2$ homogeneous fundamental bases of $\mathcal{L}_\ell$ and $\mathfrak{L}_\ell$ on $(0, \infty)$ with nonvanishing Wronskian.
  - `Mathlib.MeasureTheory` probability measures (`MeasureTheory.IsProbabilityMeasure`) and Bochner integrals for stochastic power spectra.
- **Scope notes**:
  - Six source discrepancies in `arXiv:2401.17080v2` (`sections/3.forward.tex` and `sections/4.numerics_02_spectrum.tex`) are documented in `## Formalization Notes`, each accompanied by a compiling genuine-carrier counterexample and an amended theorem.
  - Sections 4 and 6 (`sections/4.numerics_01.tex`, `sections/4.numerics_02_spectrum.tex`) contain empirical HDG (`hawen`) / `GYRE` numerical simulation plots and frequency comparisons rather than formal mathematical theorems; the mathematical definitions and formulas in those sections (discretization relative error $\mathcal{E}$, zero-gravity approximation, line-of-sight velocity observable, and synthetic power-spectrum identities) are formalized faithfully, while the empirical simulation outputs and plots lie outside the mathematical theorem scope.

## Module Inventory

- [`Background.lean`](Papers/arxiv_2401_17080/Background.lean): Inverse scale heights $\alpha_{\mathfrak{g}}$, radial Poisson gravitational potential $\phi_0'(r)$, hydrostatic deviation $E_{\mathrm{he}}(r)$, and the stratified solar background structure `SolarBackground` (`S-AtmoI`).
- [`SpectralParams.lean`](Papers/arxiv_2401_17080/SpectralParams.lean): Complex frequency $\sigma^2$, acoustic wavenumber $k_0^2$, factors $\mathsf{F}_0, \mathfrak{F}, \mathsf{F}_\ell$, Liouville factor $\mathfrak{I}_\ell$, Lamb/buoyancy frequencies, and exact equivalence of the two Schrödinger potential forms for $V_\ell(r)$.
- [`BackgroundWitness.lean`](Papers/arxiv_2401_17080/BackgroundWitness.lean): Explicit self-gravitating ($G = (4\pi)^{-1} > 0$, $R_{\mathrm{S}} = 1$) smooth background instance `canonicalSolarBackground` and joint non-vacuity checks.
- [`AbsorbingBC.lean`](Papers/arxiv_2401_17080/AbsorbingBC.lean): Upper-half-plane and principal complex square roots, atmospheric constants and cut-off frequency $\omega_t$, asymptotic gravitational potential $Q_\ell^{\mathrm{G}}$, nonlocal and local HFG/SAIG/HF/SAI ABC coefficients with quantitative Taylor bounds, and pointwise/$L^2$ error metrics.
- [`ModalODE.lean`](Papers/arxiv_2401_17080/ModalODE.lean): 3D vector differential operators, time-harmonic Galbrun operator $\boldsymbol{\mathcal{L}}$, vector spherical harmonics $(\mathbf{P}_\ell^m, \mathbf{B}_\ell^m, \mathbf{C}_\ell^m)$, modal operators $\mathfrak{L}_\ell$ and $\mathcal{L}_\ell$, Liouville conjugation, Wronskian / Abel identities, and pointwise outgoing Green's kernel $G_\ell^+$.
- [`DistributionalKernels.lean`](Papers/arxiv_2401_17080/DistributionalKernels.lean): $\mathcal{D}'((0, \infty), \mathbb{C})$ distributional derivatives of Heaviside-glued kernels, $\mathfrak{L}_\ell G_\ell^+ = \delta_s$, constancy of $\mathfrak{p}(s) / s^2$, mixed Euler derivatives of $G_\ell^{\mathrm{PP}}$, and definitions of $G_\ell^{\mathrm{BP}}, G_\ell^{\mathrm{PB}}, G_\ell^{\mathrm{BBreg}}, G_\ell^{\mathrm{BB}}$.
- [`AsymptoticsAndFirstOrder.lean`](Papers/arxiv_2401_17080/AsymptoticsAndFirstOrder.lean): Infinity limits of $\nu_\ell^2 - 1/4$, $-V_\ell$, and $r^2((-V_\ell) - Q_\ell^{\mathrm{G}})$, radiative-zone buoyancy maximum $N_{\mathrm{rad}}$, Lamb-regularized coefficients $q_1, q_2, q_3$, first-order ODE equivalence, repaired ABC conjugation, zero-gravity Galbrun reduction, and 3D radial reduction to $\mathfrak{L}_0$.
- [`OdeAndErrata.lean`](Papers/arxiv_2401_17080/OdeAndErrata.lean): Global $C^2$ homogeneous fundamental bases via Dyson series, joint ABC non-vacuity and instantiated Taylor bounds on `canonicalSolarBackground`, and compiling counterexamples for Formalization notes 1–5.
- [`GreenKernels.lean`](Papers/arxiv_2401_17080/GreenKernels.lean): Factorizations and reciprocity symmetries (Proposition 2), pointwise off-diagonal and $\mathcal{D}'((0, \infty), \mathbb{C})$ Euler operator relations (Proposition 1), modal solution integral representations for $(a_\ell^m, b_\ell^m)$, and 3D tangential-projection Dirac cancellation.
- [`AssemblingAlgorithm.lean`](Papers/arxiv_2401_17080/AssemblingAlgorithm.lean): Smoothness of $q_1, q_2, q_3$ across Lamb singularities, kernel scale invariance, 2D basis characterization, Algorithm 1 exactness (`assemble_algorithm_exact`), and joint instantiation on `canonicalSolarBackground`.
- [`PowerSpectrum.lean`](Papers/arxiv_2401_17080/PowerSpectrum.lean): Line-of-sight Doppler observable, spherical harmonic inner-product modal extraction, stochastic modal power-spectrum formulas, single-depth radial excitation covariance, `scaledCanonicalSolarBackground` ($R_{\mathrm{S}} = 2$), and Note 6 counterexample.
