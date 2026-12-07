# Formalization of `arXiv:2410.17595v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Florian J. Hindenlang, Gabriel G. Plunk, and Omar Maj, *"Computing MHD equilibria of stellarators with a flexible coordinate frame"* (`arXiv:2410.17595v3`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
(`Hindenlang_Plunk_Maj_varenna2024_frenet.tex`) of Florian J.
Hindenlang, Gabriel G. Plunk, and Omar Maj, *"Computing MHD equilibria of stellarators with a
flexible coordinate frame"* (`arXiv:2410.17595v3`), together with compiling counterexamples in
`Papers/arxiv_2410_17595/ErrataCounterexamples.lean` and the amended statements formalized in
`Papers/arxiv_2410_17595/`.

---

### 1. Missing diagonal terms and cross-term factor of 2 in the MHD magnetic energy integrand (Section 2.1, Eq. (5), line 255)

- **Source statement**: Eq. (5) expresses the total MHD energy as
  $$W(X^1,X^2,\lambda) = \int_\Omega \frac{1}{2\mu_0}\mathbf{B}^2 + \frac{p(\rho)}{\gamma-1}\,dV = \int_0^1\int_0^{2\pi}\int_0^{2\pi} \left(\frac{1}{2\mu_0}\frac{1}{\sqrt{g}}(b^\vartheta g_{\vartheta\zeta} b^\zeta) + \frac{p(\rho)}{\gamma-1}\sqrt{g}\right) d\rho\,d\vartheta\,d\zeta,$$
  where $\mathbf{B} = \frac{1}{\sqrt{g}}(b^\vartheta \mathbf{e}_\vartheta + b^\zeta \mathbf{e}_\zeta)$ (Eq. (4)).
- **Note**: Expanding $\mathbf{B}^2 \sqrt{g} = \frac{1}{\sqrt{g}} \|b^\vartheta \mathbf{e}_\vartheta + b^\zeta \mathbf{e}_\zeta\|^2$ using $g_{\alpha\beta} = \mathbf{e}_\alpha \cdot \mathbf{e}_\beta$ produces the full symmetric quadratic form
  $$\mathbf{B}^2 \sqrt{g} = \frac{(b^\vartheta)^2 g_{\vartheta\vartheta} + 2 b^\vartheta b^\zeta g_{\vartheta\zeta} + (b^\zeta)^2 g_{\zeta\zeta}}{\sqrt{g}}.$$
  The printed integrand omits both diagonal terms $(b^\vartheta)^2 g_{\vartheta\vartheta}$ and $(b^\zeta)^2 g_{\zeta\zeta}$ as well as the factor of $2$ in $2 b^\vartheta b^\zeta g_{\vartheta\zeta}$. In particular, in any orthogonal coordinate system ($g_{\vartheta\zeta} = 0$, such as the periodic cylinder or cylindrical $(R, Z, \phi)$ coordinates), the printed magnetic-energy integrand vanishes identically even when $\mathbf{B} \neq 0$.
- **Counterexample**: `Papers.arxiv_2410_17595.erratum_eq5_magnetic_energy_integrand_counterexample` (`Papers/arxiv_2410_17595/ErrataCounterexamples.lean`) evaluates the periodic cylinder map (`periodicCylinderMap`, $\det Dh = 1 > 0$) with $\Phi(\rho) = \rho$, $\chi = 0$, and $\lambda = 0$ at $\rho = 1/2 > 0$, obtaining $|\mathbf{B}|^2 \sqrt{g} = 1$ whereas $(b^\vartheta g_{\vartheta\zeta} b^\zeta)/\sqrt{g} = 0$.
- **Amended formalization**: `Papers.arxiv_2410_17595.norm_sq_magFieldVec_mul_jacobianDetAt` (`Papers/arxiv_2410_17595/CoordinateMaps.lean`).

---

### 2. Discrete midpoint grid exclusion of odd multiples requires $2 n_{\mathrm{FP}} \mid n_p$ (Section 4.1, line 428)

- **Source statement**: Under the standing interface hypothesis of Section 3.3 (`\label{sec:gff_interface}`, item 3) that $n_p$ is a multiple of the field periodicity $n_{\mathrm{FP}}$, Section 4.1 states that the midpoint grid $\zeta_i = \frac{i - 1/2}{n_p}(2\pi)$ ($i = 1, \dots, n_p$) excludes both the zero-curvature points $\zeta = [1, 3, \dots, 2n_{\mathrm{FP}}-1]\frac{\pi}{n_{\mathrm{FP}}}$ and the jump points $\zeta = [0, 2, \dots, 2n_{\mathrm{FP}}]\frac{\pi}{n_{\mathrm{FP}}}$.
- **Note**: Writing $n_p = m \cdot n_{\mathrm{FP}}$ ($m \ge 1$), the grid $\zeta_i$ avoids the even multiples $2k\pi / n_{\mathrm{FP}}$ for every $m \ge 1$, because $2(i-1) + 1$ is odd while $2mk$ is even. However, $\zeta_i = (2k+1)\pi / n_{\mathrm{FP}}$ is equivalent to $2(i-1) + 1 = m(2k+1)$, which has no solution for all $(i, k)$ if and only if $m$ is **even** ($2 n_{\mathrm{FP}} \mid n_p$). Whenever $m$ is odd, the midpoint node $i = (m + 1)/2$ lands directly on $\pi / n_{\mathrm{FP}}$.
- **Counterexample**: `Papers.arxiv_2410_17595.erratum_sec4_1_gridPoint_odd_multiple_counterexample` (`Papers/arxiv_2410_17595/ErrataCounterexamples.lean`) exhibits $n_p = n_{\mathrm{FP}} = 2$ ($m = 1$), where $\zeta_1 = \pi / 2 = 1 \cdot \pi / n_{\mathrm{FP}}$.
- **Amended formalization**: `Papers.arxiv_2410_17595.gridPoint_ne_even_multiple`, `Papers.arxiv_2410_17595.gridPoint_avoids_odd_multiple_iff`, and `Papers.arxiv_2410_17595.gridPoint_avoids_odd_multiple_of_dvd` (`Papers/arxiv_2410_17595/FrameConstructions.lean`).

---

### 3. Sign of $\varepsilon^-$ in semi-axis recovery when $a < b$ (Appendix B, Eq. (30), line 764)

- **Source statement**: With minor radius $a$, major radius $b$, and $\varepsilon^{\pm} = (a \pm b)/2$, Eq. (30) writes
  $$a = \varepsilon^+ + \varepsilon^-, \quad b = \varepsilon^+ - \varepsilon^-, \quad \varepsilon^{(\pm)} = \frac{1}{2}\sqrt{(x^1_c \pm x^2_s)^2 + (x^1_s \mp x^2_c)^2}.$$
- **Note**: Evaluating the nonnegative square roots yields
  $$\varepsilon^+_{\mathrm{rec}} := \frac{1}{2}\sqrt{(x^1_c + x^2_s)^2 + (x^1_s - x^2_c)^2} = \left|\frac{a + b}{2}\right|, \qquad \varepsilon^-_{\mathrm{rec}} := \frac{1}{2}\sqrt{(x^1_c - x^2_s)^2 + (x^1_s + x^2_c)^2} = \left|\frac{a - b}{2}\right|.$$
  When $a < b$ ($a$ minor radius, $b$ major radius), $\varepsilon^- = (a - b)/2 < 0$, so $\varepsilon^-_{\mathrm{rec}} = -\varepsilon^- = (b - a)/2 > 0$. Consequently $\varepsilon^+_{\mathrm{rec}} + \varepsilon^-_{\mathrm{rec}} = b$ and $\varepsilon^+_{\mathrm{rec}} - \varepsilon^-_{\mathrm{rec}} = a$, swapping $a$ and $b$.
- **Counterexample**: `Papers.arxiv_2410_17595.erratum_appB_semiAxes_order_counterexample` (`Papers/arxiv_2410_17595/ErrataCounterexamples.lean`) exhibits $a = 1 < b = 2$, $\Gamma_e = \vartheta_0 = 0$, where $\varepsilon^+_{\mathrm{rec}} + \varepsilon^-_{\mathrm{rec}} = 2 \neq a$ and $\varepsilon^+_{\mathrm{rec}} - \varepsilon^-_{\mathrm{rec}} = 1 \neq b$.
- **Amended formalization**: `Papers.arxiv_2410_17595.half_sqrt_plus_eq`, `Papers.arxiv_2410_17595.half_sqrt_minus_eq`, `Papers.arxiv_2410_17595.recover_axes_of_le`, and `Papers.arxiv_2410_17595.recover_axes_swapped_of_le` (`Papers/arxiv_2410_17595/RotatedEllipse.lean`).

---

### 4. Branch range and zero-denominator singularities of single-argument $\arctan$ in angle recovery (Appendix B, Eq. (31), line 769)

- **Source statement**: Eq. (31) writes
  $$\Gamma_e \pm \vartheta_0 = \arctan\left(\frac{x^1_s \pm x^2_c}{x^2_s \mp x^1_c}\right).$$
- **Note**: Single-argument $\arctan$ takes values in $(-\pi/2, \pi/2)$ and therefore only recovers $\Gamma_e \pm \vartheta_0$ when $\Gamma_e \pm \vartheta_0 \in (-\pi/2, \pi/2)$; outside this interval it differs by an integer multiple of $\pi$, and at $\Gamma_e \pm \vartheta_0 \equiv \pm \pi/2 \pmod{\pi}$ the denominator $x^2_s \mp x^1_c$ vanishes. Using the two-argument quadrant-aware $\operatorname{atan2}(x^1_s \pm x^2_c,\, x^2_s \mp x^1_c)$ (when $a < b$ and $a + b > 0$) recovers $\Gamma_e \pm \vartheta_0$ uniquely across $(-\pi, \pi]$ without division by zero.
- **Counterexamples**: `Papers.arxiv_2410_17595.erratum_appB_arctan_branch_counterexample` ($a = 1 < b = 2$, $\Gamma_e = \pi$, $\vartheta_0 = 0$, giving $\arctan(0) = 0 \neq \pi$) and `Papers.arxiv_2410_17595.erratum_appB_arctan_zero_denom_counterexample` ($a = 1 < b = 2$, $\Gamma_e = \pi/2$, $\vartheta_0 = 0$, giving $x^2_s - x^1_c = 0$) in `Papers/arxiv_2410_17595/ErrataCounterexamples.lean`.
- **Amended formalization**: `Papers.arxiv_2410_17595.arctan_add_shift`, `Papers.arxiv_2410_17595.arctan_sub_shift`, `Papers.arxiv_2410_17595.recover_angles_arctan`, and `Papers.arxiv_2410_17595.recover_angles_arctan2` (`Papers/arxiv_2410_17595/RotatedEllipse.lean`).

## Source & Attribution

- **Title**: *Computing MHD equilibria of stellarators with a flexible coordinate frame*
- **Author(s)**: Florian J. Hindenlang, Gabriel G. Plunk, Omar Maj
- **Copyright**: Copyright © 2024 Florian J. Hindenlang, Gabriel G. Plunk, Omar Maj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.17595 (`arXiv:2410.17595v3`); arXiv physics.plasm-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All mathematical definitions, coordinate transformations, differential-geometric properties of $G$-frames, Frenet-frame discontinuity analyses, discrete grid exclusion theorems, Fourier surface-frame constructions, and rotated-ellipse parameter recovery formulas from `Hindenlang_Plunk_Maj_varenna2024_frenet.tex` are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Numerical GVEC solver convergence runs and visualizations on the `N2-12` and QUASR configurations in Section 5 are empirical finite-element/Fourier experiments rather than mathematical theorems; the analytical definition of the arc-length-averaged minor radius $\bar{a}$ in Eq. (19) is formalized in `Papers/arxiv_2410_17595/CoordinateMaps.lean`. Verified mathematical discrepancies in the source preprint are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2410_17595.lean` — Root umbrella importing all paper modules.
- `Papers/arxiv_2410_17595/Defs.lean` — Coordinate partial derivatives, induced metric tensor, Jacobian determinant, `GFrame` and `IsClosedGFrame`, $G$-frame coordinate mapping $h$, tangential derivative vector $\tilde{\mathbf{T}}_q$, Jacobian $\mathcal{J}_h$, metric tensor $G$, flux-tilted map $\tilde{X}$, reference frames, and circular-torus non-vacuity witnesses.
- `Papers/arxiv_2410_17595/CoordinateMaps.lean` — Sections 2.1–2.2, Section 5, and Appendix A: Jacobian and metric pullback under composition, local diffeomorphism criterion, contravariant magnetic field divergence-free and energy integrand identities, affine expansion $\mathcal{J}_h = \mathcal{J}_0 + q^1\mathcal{J}_1 + q^2\mathcal{J}_2$, minimum-distance singular locus $(q^1_{\min}, q^2_{\min})$, $d_{\min}$, zero-Jacobian line, positive-Jacobian half-plane and disk, and squared average minor radius $\bar{a}^2$.
- `Papers/arxiv_2410_17595/FrenetFlips.lean` — Section 3.1 and Section 2.2: arc-length reparametrization of the Frenet–Serret equations, asymptotic expansion of $\mathbf{B}^F$ and $\mathbf{N}^F$ near an isolated zero of curvature $\kappa$, parity criterion for frame flips, planar cubic ($\zeta, \zeta^3, 0$) and quartic ($\zeta, \zeta^4, 0$) curve examples, and the Frenet Jacobian curvature-radius identity $d_{\min} = 1/\kappa$.
- `Papers/arxiv_2410_17595/FrameConstructions.lean` — Sections 3.2–3.3 and 4.1–4.2: rigid in-plane frame rotation, invariance of $\mathcal{J}_1^2 + \mathcal{J}_2^2$, signed Frenet untwisting angle $\Gamma^{\mathrm{N2-12}}$, discrete midpoint grid exclusion criterion ($2 n_{\mathrm{FP}} \mid n_p$), and first-Fourier-mode boundary-surface frame construction (`quasrGFrame`).
- `Papers/arxiv_2410_17595/RotatedEllipse.lean` — Appendix B: equivalence of geometric and first-harmonic Fourier representations of a centered rotated ellipse, semi-axis recovery, and principal-branch (`Real.arctan`) and four-quadrant (`Real.arctan2`) angle recovery.
- `Papers/arxiv_2410_17595/ErrataCounterexamples.lean` — Compiling counterexamples for the four discrepancies documented in `## Formalization Notes`.
- `## Formalization Notes` — Detailed mathematical notes on verified source discrepancies and their amended theorems.

## Building

```bash
lake build
```
