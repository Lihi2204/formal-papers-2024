# Boundary Accumulations of Active Rods in Microchannels with Elliptical Cross-Section

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical derivations and mathematical results in Chase Brown, Mykhailo Potomkin, and Shawn Ryan, *Boundary accumulations of active rods in microchannels with elliptical cross-section* (`arXiv:2409.04950v1`), proved under standard Lean axioms.

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source (`main.tex`, `arXiv:2409.04950v1`) during formalization in Lean 4, together with counterexamples and corrected statements proved in `Papers/arxiv_2409_04950/`.

1. **Sign of the axial pressure gradient in the volume flow rate formula (`Section 2`, `main.tex`, line 283)**:
   - **Original statement**: For the elliptical Poiseuille axial velocity profile
     $$w(x, y) = \frac{a^2 b^2 [\Pi]}{2\mu(a^2 + b^2)}\left[\frac{x^2}{a^2} + \frac{y^2}{b^2} - 1\right]$$
     on $\Omega = \{x^2/a^2 + y^2/b^2 < 1\}$, the volume flow rate is stated as
     $$\nu_e = \int_{\Omega} |w(x, y)|\,\mathrm{d}x\,\mathrm{d}y = \frac{[\Pi]\kappa}{\mu},$$
     where $\kappa = \int_{\Omega} |\hat{w}(x, y)|\,\mathrm{d}x\,\mathrm{d}y = \frac{\pi a^3 b^3}{4(a^2 + b^2)} > 0$, without restricting the sign of $[\Pi]$.
   - **Counterexample**: For $a = 1$, $b = 1$, $\mu = 1$, and axial pressure gradient $[\Pi] = -1$ (so $w(x, y) = \frac{1}{4}(1 - x^2 - y^2) > 0$ inside the unit disk, corresponding to positive downstream flow in the $+z$-direction), $\int_{\Omega} |w(x, y)|\,\mathrm{d}x\,\mathrm{d}y = \pi/8 > 0$, whereas $[\Pi]\kappa/\mu = -\pi/8 < 0$ (formalized in `Papers.arxiv_2409_04950.integral_abs_poiseuilleVelocity_neg_pGrad_counterexample` in [`StokesChannel.lean`](Papers/arxiv_2409_04950/StokesChannel.lean)).
   - **Corrected statement**: For $a > 0$, $b > 0$, and $\mu > 0$,
     $$\nu_e = \int_{\Omega} |w(x, y)|\,\mathrm{d}x\,\mathrm{d}y = \frac{|[\Pi]|\kappa}{\mu}$$
     (proved in `Papers.arxiv_2409_04950.integral_abs_poiseuilleVelocity` in [`StokesChannel.lean`](Papers/arxiv_2409_04950/StokesChannel.lean)).

2. **Missing rod length factor $\ell$ in the parallel drag eigenvalue of $M_\eta$ (`Supplementary Information Section 2, Remark 1`, `main.tex`, line 613)**:
   - **Original statement**: After defining the anisotropic slender-body drag matrix
     $$M_\eta = \eta_\perp \ell \boldsymbol{p}\boldsymbol{p}^{\mathrm{T}} + \eta_\parallel \ell (\mathrm{I} - \boldsymbol{p}\boldsymbol{p}^{\mathrm{T}})$$
     (line 607), the text states $M_\eta \boldsymbol{p} = \eta_\perp \boldsymbol{p}$ (line 613), omitting the rod length factor $\ell$ before restoring $\eta_\perp \ell$ in the denominator of the next displayed equation (line 616).
   - **Counterexample**: For $\boldsymbol{p} = (0, 0, 1)^{\mathrm{T}}$ (`orientationVec 0 0`), $\eta_\perp = 1$, $\eta_\parallel = 2$, and $\ell = 2$, $M_\eta \boldsymbol{p} = (0, 0, 2)^{\mathrm{T}} \ne (0, 0, 1)^{\mathrm{T}} = \eta_\perp \boldsymbol{p}$ (formalized in `Papers.arxiv_2409_04950.slenderBodyDragMatrix_mulVec_self_ne_without_length` in [`RodDynamics.lean`](Papers/arxiv_2409_04950/RodDynamics.lean)).
   - **Corrected statement**: For any unit orientation vector $\|\boldsymbol{p}\| = 1$, $M_\eta \boldsymbol{p} = (\eta_\perp \ell)\boldsymbol{p}$ and $M_\eta^{-1}\boldsymbol{p} = (\eta_\perp \ell)^{-1}\boldsymbol{p}$ (proved in `Papers.arxiv_2409_04950.slenderBodyDragMatrix_mulVec_self` and `Papers.arxiv_2409_04950.slenderBodyDragInv_mulVec_self` in [`RodDynamics.lean`](Papers/arxiv_2409_04950/RodDynamics.lean)).

## Source & Attribution

- **Title**: *Boundary accumulations of active rods in microchannels with elliptical cross-section*
- **Author(s)**: Chase Brown, Mykhailo Potomkin, Shawn Ryan
- **Copyright**: Copyright © 2024 Chase Brown, Mykhailo Potomkin, Shawn Ryan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04950 (`arXiv:2409.04950v1`); arXiv cond-mat.soft (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical definitions, derivations, and analytical results in `main.tex` (`arXiv:2409.04950v1`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 3 and Supplementary Information Section 1 also report Monte Carlo simulation plots and videos (`Figures 2–5` and `SI Videos 1–7`), while every analytical formula derived in those sections (equal-area curvature vicinities, geometric angle `α*`, and area-preserving eccentricity parameterization) is formalized alongside the complete analytical derivations in Sections 2 and 4 and Supplementary Information Sections 2 and 3.

## Module Map

- [`Papers/arxiv_2409_04950.lean`](Papers/arxiv_2409_04950/): Root umbrella importing all formalization modules.
- [`Papers/arxiv_2409_04950/RodDynamics.lean`](Papers/arxiv_2409_04950/RodDynamics.lean): Three-dimensional spherical frame $(\boldsymbol{p}, \boldsymbol{e}_\varphi, \boldsymbol{e}_\theta)$, linearized relative velocity integrals along $[-\ell/2, \ell/2]$, bulk force and torque balance equivalences (`eqs. (1)–(8)`), confinement non-penetration projection (`eq. (12)`), wall reaction force and wall torque derivation (`eq. (13)`, `eqs. (SI-1)–(SI-11)`), and anisotropic slender-body drag equivalence (`SI Remark 1`, `eqs. (SI-12)–(SI-17)`).
- [`Papers/arxiv_2409_04950/StokesChannel.lean`](Papers/arxiv_2409_04950/StokesChannel.lean): Reduction of the 3D Stokes equations (`eq. (9)`) to the 2D Poisson boundary-value problem (`eq. (10)`), analytical elliptical Poiseuille velocity profile, geometric conductance $\kappa = \pi a^3 b^3 / (4(a^2 + b^2))$, volume flow rate $\nu_e = |[\Pi]|\kappa / \mu = (\pi a b / 2)|w(0, 0)|$ (`eq. (11)`), closest-point wall projection stationarity, equal-area high/low-curvature vicinity ratio $n_a / n_b = a / b$, geometric angle $\alpha^*$, and area-preserving eccentricity parameterization (`Sections 2–3`).
- [`Papers/arxiv_2409_04950/EllipticLakeDistribution.lean`](Papers/arxiv_2409_04950/EllipticLakeDistribution.lean): Elliptical boundary parameterization, unit Frenet frame $(\boldsymbol{\tau}, \boldsymbol{n})$, Frenet normal derivative (`eq. (SI-22)`), curvature extrema $b/a^2 \le \kappa(\alpha) \le a/b^2$, outward normal angle pushforward, and stationary boundary distribution $f(\alpha) = \frac{ab}{2\pi(b^2\cos^2\alpha + a^2\sin^2\alpha)}$ with normalization and extrema (`eq. (14)`, `Section 4`, `SI Section 3.1`).
- [`Papers/arxiv_2409_04950/WallTorqueBifurcation.lean`](Papers/arxiv_2409_04950/WallTorqueBifurcation.lean): Two-dimensional wall-attached orientation and position ODEs (`eqs. (SI-16)–(SI-20)`), relative wall angle $\psi$ and coupled $(\alpha, \psi)$ system (`eqs. (SI-21)–(SI-25)`), circular-lake reduction (`eq. (15)` / `eq. (SI-26)`), pitchfork bifurcation at $\mathcal{T}_{\mathrm{crit}} = \ell / (6R)$, linear stability exchange and phase-portrait signs on $(-\pi, \pi)$, planar limit $R \to +\infty$, and coexistence of high-curvature trapping regions and low-curvature clearing regions on an ellipse (`Section 4`, `SI Section 3.2`).
