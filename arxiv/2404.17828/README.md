# Aharonov–Bohm Effect and Superoscillations (`arxiv-2404.17828`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Proposition 3.2 (`main.tex`, lines 619–742): Divergence of the Unregularized Radial Oscillatory Integral and Non-Vanishing of the Outer Arc Integral

#### Source location

`main.tex`, Section 3, Proposition 3.2 (lines 619–637) and its proof (lines 638–742, specifically
lines 682–698 and 720–729).

#### Mathematical explanation and counterexample

Proposition 3.2 asserts that for real parameters $a, b \in \mathbb{R}$, the raw oscillatory polar
integral
\[
  \frac{M}{2 \pi \hbar t} e^{\frac{i M}{2 \hbar t} r^2}
  \int_0^{2\pi} \int_0^\infty e^{\frac{i M}{2 \hbar t} \rho^2}\,
    F_\xi(r, \phi, \theta, t, \rho)\,
    e^{i \rho (a \cos \theta + b \sin \theta)}\, \rho\, \mathrm{d}\rho\, \mathrm{d}\theta
\]
equals the absolutely convergent Fresnel integral (13) along the rotated ray
$\rho = u e^{i \pi / 4}$, by applying Cauchy's theorem to
\[
  g(z):= e^{\frac{i M}{2 \hbar t} z^2}\, F_\xi(r, \phi, \theta, t, z)\,
    e^{i z (a \cos \theta + b \sin \theta)}\, z
\]
on the circular sector $0 \le u \le R$, $0 \le \alpha \le \pi / 4$ and claiming (lines 693–698)
that the outer circular arc integral $I_2(R)$ satisfies
\[
  |I_2(R)|
  = R^2 \int_0^{\pi / 4} e^{-\frac{M}{2 \hbar t} R^2 \sin(2 \alpha)}\,
      |F_\xi(r, \phi, \theta, t, R e^{i \alpha})|\,
      e^{-R \sin(\alpha)(a \cos \theta + b \sin \theta)}\, \mathrm{d}\alpha
  \le R^2 e^{-\frac{M}{2 \hbar t} R^2} \int_0^{\pi / 4} \cdots
  \longrightarrow 0 \qquad (R \to \infty).
\]
That inequality reverses the direction of $\sin(2 \alpha) \in [0, 1]$ inside the negative
exponential ($\sin(2 \alpha) \le 1$ gives $e^{-\gamma R^2 \sin(2 \alpha)} \ge e^{-\gamma R^2}$,
not $\le$, and $\sin(2 \alpha)$ vanishes at $\alpha = 0$). Even with Jordan's inequality
$\sin(2 \alpha) \ge \frac{4}{\pi} \alpha$ on $[0, \pi / 4]$, the Gaussian arc integral only gains
$O(R^{-2})$, which cancels the $R^2$ prefactor from $z\, \mathrm{d}z = i R^2 e^{2 i \alpha}\,
\mathrm{d}\alpha$ and leaves an $O(1)$ oscillatory boundary term rather than $o(1)$.

Concretely, let $M, \hbar, t > 0$, $r > 0$ be any strictly positive physical parameters and take
magnetic flux $\xi = 0$. By Jacobi–Anger (`Complex.besselShiftSeries_zero`),
\[
  F_0(r, \phi, \theta, t, z) = \exp\!\Bigl(-i \frac{M r}{\hbar t} z \cos(\phi - \theta)\Bigr).
\]
1. **Pointwise radial and arc divergence (`φ = θ + π / 2`, `a = b = 0`)**: Since
   $\cos(\pi / 2) = 0$, we have $F_0(r, \theta + \pi / 2, \theta, t, z) = 1$, so
   $g(z) = z e^{i \gamma z^2}$ with $\gamma = \frac{M}{2 \hbar t} > 0$. Then
   \[
     I_1(R) = \int_0^R \rho e^{i \gamma \rho^2}\, \mathrm{d}\rho
     = \frac{e^{i \gamma R^2} - 1}{2 i \gamma}
   \]
   oscillates on a circle of radius $(2 \gamma)^{-1} = \hbar t / M > 0$ without converging as
   $R \to \infty$, and by Cauchy's sector identity $I_1(R) + I_2(R) + I_3(R) = 0$ with
   $I_3(R) \to (2 i \gamma)^{-1}$, the outer arc integral satisfies
   \[
     I_2(R) = -\frac{e^{i \gamma R^2}}{2 i \gamma} + o(1),
     \qquad |I_2(R)| \longrightarrow \frac{\hbar t}{M} > 0 \ne 0.
   \]
2. **Full $\theta$-integrated divergence at resonant real frequencies**: Taking real frequencies
   $a = \frac{M r}{\hbar t} \cos \phi$ and $b = \frac{M r}{\hbar t} \sin \phi$ at $\xi = 0$ cancels
   the Bessel phase identically across all $\theta \in [0, 2\pi]$, so even after integrating over
   $\theta \in [0, 2\pi]$,
   \[
     \int_0^{2\pi} \int_0^R e^{\frac{i M}{2 \hbar t} \rho^2}\, F_0(r, \phi, \theta, t, \rho)\,
       e^{i \rho (a \cos \theta + b \sin \theta)}\, \rho\, \mathrm{d}\rho\, \mathrm{d}\theta
     = 2\pi \cdot \frac{e^{i \gamma R^2} - 1}{2 i \gamma}
   \]
   fails to converge as $R \to \infty$.

#### Compiling Lean disproofs

Proved in `Papers/arxiv_2404_17828/FresnelPropagator.lean` (supporting general counterexamples in
`PaperLib/Analysis/Contour/SectorIntegral.lean`):

- `Papers.arxiv_2404_17828.not_integrableOn_unregularized_radialIntegrand`: for all real parameters at
  $\xi = 0$, the unregularized radial integrand has norm identically $\rho$ on $(0, \infty)$ and is
  not Lebesgue integrable on $(0, \infty)$.
- `Papers.arxiv_2404_17828.not_tendsto_unregularized_radialIntegral_pos_radius`: for any $M > 0$,
  $\hbar > 0$, $t > 0$, and any $r, \theta \in \mathbb{R}$ (including all $r > 0$), at $\xi = 0$,
  $\phi = \theta + \pi / 2$, $a = b = 0$, the partial radial integral $\int_0^R \cdots\,
  \mathrm{d}\rho$ has no limit as $R \to \infty$.
- `Papers.arxiv_2404_17828.not_tendsto_unregularized_arcIntegral_pos_radius`: at the same parameters,
  the outer $[0, \pi / 4]$ circular arc integral $I_2(R)$ does not converge to $0$ as
  $R \to \infty$.
- `Papers.arxiv_2404_17828.not_tendsto_unregularized_doubleIntegral_pos_radius`: for any $M > 0$,
  $\hbar > 0$, $t > 0$, and any $r, \phi \in \mathbb{R}$ (including all $r > 0$), at $\xi = 0$ with
  real frequencies $a = \frac{M r}{\hbar t} \cos \phi$ and $b = \frac{M r}{\hbar t} \sin \phi$, the
  full $[0, 2\pi]$-integrated radial integral diverges as $R \to \infty$.

#### Sharp amended theorem

In quantum-mechanical path-integral propagators, oscillatory Fresnel integrals are interpreted via
an infinitesimal Gaussian (Abel/heat-kernel) damping $e^{-\varepsilon \rho^2}$ ($\varepsilon > 0$,
$\varepsilon \to 0^+$), corresponding to $t \mapsto t - i 0^+$. Inserting $e^{-\varepsilon z^2}$ on
the sector $z = R e^{i \alpha}$ ($\alpha \in [0, \pi / 4]$) produces the real Gaussian exponent
\[
  -\bigl(\varepsilon \cos(2 \alpha) + \gamma \sin(2 \alpha)\bigr) R^2
  \le -\min(\varepsilon, \gamma)\, R^2 < 0
\]
uniformly across the entire arc $\alpha \in [0, \pi / 4]$ (since $\cos(2\alpha) + \sin(2\alpha)
\ge 1$ on $[0, \pi / 4]$), so the damped arc integral vanishes super-exponentially as $R \to \infty$
for every $\varepsilon > 0$, and Lebesgue dominated convergence as $\varepsilon \to 0^+$ on the
rotated ray recovers equation (13) unconditionally for all $\xi, r \ge 0, \phi, t > 0$ and all
$a, b \in \mathbb{C}$:

- `Papers.arxiv_2404_17828.abDampedOscSol_eq_rotated`: exact $\pi / 4$ contour rotation identity for
  every fixed $\varepsilon > 0$ (noting also that for non-integer $\xi \notin \mathbb{Z}$, $F_\xi$
  has a branch point at $z = 0$ rather than being entire on $\mathbb{C}$, which our sector Cauchy
  theorem `Complex.integral_sector_zero_eq` handles directly because $z F_\xi(z)$ is continuous up
  to the vertex $z = 0$ and holomorphic on the open sector).
- `Papers.arxiv_2404_17828.tendsto_abDampedOscSol_eq_abFresnelSol`:
  $\lim_{\varepsilon \to 0^+} \psi_{a, b}^{(\varepsilon)}(r, \phi, t) = \psi_{a, b}(r, \phi, t)$,
  where $\psi_{a, b}(r, \phi, t)$ is the convergent Fresnel integral (13) used throughout
  Section 4.

---

### Minor Proof-Only Notes (No Statement Repair Needed)

Two minor slips inside intermediate proof calculations do not affect the truth or hypotheses of
their theorem statements, which are proved in full as stated:

1. **Lemma 3.1 (lines 544 and 578)**: Line 544 writes $\frac{M r \rho}{2 \hbar t}$
   in place of $\frac{M r \rho}{\hbar t}$ from equation (10), and line 578 asserts
   $\Gamma(k + 1 + \xi_f) \ge \Gamma(k + 1) = k!$ for $k = 0$ and $\xi_f \in [0, 1)$ (whereas
   $\Gamma(3/2) = \sqrt{\pi}/2 < 1 = \Gamma(1)$; see `Real.Gamma_three_halves_lt_Gamma_one`). Using
   $\Gamma(s) \ge 1/2$ on $[1, 2]$ and monotonicity of $\Gamma$ on $[2, \infty)$
   (`PaperLib.Analysis.SpecialFunctions.BesselSeriesBound`) yields the exact statement of
   Lemma 3.1 (`Papers.arxiv_2404_17828.lemma_EFFEXI`) for equation (10) as stated.
2. **Theorem 4.5 (lines 921 and 1149–1155)**: Line 921 cites equation (19) in
   prose instead of equation (20) for $\mathcal{U}(r, \phi, t; \mathcal{D}_w)$, and lines
   1149–1155 omit $\hbar$ in $\frac{M}{4 t}$ when bounding $\Lambda < \infty$. Retaining the exact
   factor $\frac{M}{4 \hbar t}$ throughout proves Theorem 4.5
   (`Papers.arxiv_2404_17828.isContinuousOnExpType_abInfOrderOp` and `abInfOrderOpCLM`) unconditionally.

## Source & Attribution

- **Title**: *Aharonov-Bohm effect and superoscillations*
- **Author(s)**: Fabrizio Colombo, Elodie Pozzi, Irene Sabadini, Brett D. Wick
- **Copyright**: Copyright © 2025 Fabrizio Colombo, Elodie Pozzi, Irene Sabadini, Brett D. Wick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.17828 (`arXiv:2404.17828v1`); DOI: https://doi.org/10.1063/5.0276713; Journal of Mathematical Physics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical results in
`main.tex` (`arXiv:2404.17828`) on the Schrödinger time evolution of
superoscillatory initial data in a two-dimensional Aharonov–Bohm magnetic-flux potential, via
Fresnel contour representations and continuous infinite-order differential operators on the algebra
$A_1$ of entire functions of exponential type. All declarations in `Papers/arxiv_2404_17828/` are
isolated inside `namespace Papers.arxiv_2404_17828`.

## Module Structure

- `Preliminaries.lean` (Section 2):
  - Generalized 1D and multivariate Fourier sequences, superoscillation sets, and superoscillating
    sequences (`generalizedFourierSeq`, `IsSuperoscillatingSeq`, `generalizedFourierSeqMulti`,
    `IsSuperoscillatingSeqMulti`), together with the characterization
    `isSuperoscillatingSeq_superoscCoeff_iff` ($|a| > 1$) for the archetypal weak-value sequence
    $F_n(x, a)$.
  - Supershift property (`supershiftSeq`, `AdmitsSupershift`) and transfer under continuous linear
    operators on $A_1$ (`admitsSupershift_of_isContinuousOnExpType`).
  - Planar superoscillatory initial datum $Y_n(x, y, a)$ (`superoscInitialDatum`) and locally
    uniform / compact-set convergence $\lim_{n \to \infty} Y_n(x, y, a) = e^{i g(a) x} e^{i h(a) y}$
    (`tendsto_superoscInitialDatum`, `tendstoUniformlyOn_superoscInitialDatum_of_isCompact`) for
    arbitrary entire functions $g, h : \mathbb{C} \to \mathbb{C}$.
  - Exponential-type algebra $A_1$ (`expTypeSubalgebra`), Taylor-coefficient characterization
    `mem_A1_iff_taylorCoeff_bound` (Lemma 2.7), and Gamma Hölder bound
    `gamma_div_add_one_le_factorial_rpow` (Lemma 2.8).
- `FresnelPropagator.lean` (Section 3):
  - Aharonov–Bohm Bessel series kernel $F_\xi$ (`abSeriesKernel`) and Green's function $K$
    (`abPropagator`) in both $J_{|n - \xi|}$ and $I_{|n - \xi|}$ forms.
  - Polynomial-exponential growth bounds `norm_abSeriesKernel_le` and `lemma_EFFEXI`
    (Lemma 3.1).
  - Fresnel integral solution $\psi_{a, b}(r, \phi, t)$ (`abFresnelSol`), radial and product
    integrability, compiling disproofs of the unregularized oscillatory radial integral in
    Proposition 3.2, and the sharp Abel-regularized ($\varepsilon \to 0^+$) $\pi / 4$ contour
    identity `abDampedOscSol_eq_rotated` and `tendsto_abDampedOscSol_eq_abFresnelSol`.
- `InfiniteOrderSupershift.lean` (Section 4):
  - Gaussian moment coefficients $c_{m, \ell}(r, \phi, t)$ (`abMomentCoeff`), uniform Gamma bound
    `exists_norm_abMomentCoeff_le` (equation (25)), and bivariate power-series expansion
    `abFresnelSol_eq_tsum` (Lemma 4.1).
  - Aharonov–Bohm infinite-order differential operators $\mathcal{G}_{m, \ell}(\mathcal{D}_w)$
    (`abDiffOpG`), $\mathcal{H}_\ell(\mathcal{D}_w)$ (`abDiffOpH`), and
    $\mathcal{U}(r, \phi, t; \mathcal{D}_w)$ (`abInfOrderOp`), and operator representation
    `abFresnelSol_eq_abInfOrderOp_eval_zero` (Theorem 4.4).
  - Continuity of $\mathcal{U}$ on $A_1$ (`isContinuousOnExpType_abInfOrderOp`, Theorem 4.5) and
    bounded Banach-space action `abInfOrderOpCLM : ExpTypeSpace B →L[ℂ] ExpTypeSpace (e * B)`.
  - Evolved superoscillatory solution $\Psi_n(r, \phi, t)$ (`abSuperoscSol`), supershift convergence
    `tendsto_abSuperoscSol` and `admitsSupershift_abFresnelSol` (Theorem 4.6), and
    intended-domain joint non-vacuity witness `exists_nonvacuous_aharonovBohm_supershift`.

## Supporting `PaperLib` Modules

- `PaperLib.Analysis.SpecialFunctions.GammaHolder`
- `PaperLib.Analysis.Complex.ExponentialTypeSpace`
- `PaperLib.Analysis.SpecialFunctions.BesselSeriesBound`
- `PaperLib.Analysis.Contour.SectorIntegral`
