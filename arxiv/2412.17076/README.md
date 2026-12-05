# Oscillating Turing Patterns, Chaos and Strange Attractors (`arXiv:2412.17076`)

Lean 4 formalization of the analytical and numerical-analysis results in Benjamin Aymard, *"Oscillating Turing patterns, chaos and strange attractors in a reaction-diffusion system augmented with self- and cross-diffusion terms"* (`arXiv:2412.17076`).

## Formalization Notes

The following mathematical discrepancies were identified in `spectral.tex` (`arXiv:2412.17076`) during formalization:

### 1. Aliasing Error and Truncation Cutoff in Proposition 1 and Eq. (14)

- **Source location**: `spectral.tex` (`arXiv:2412.17076`), Section 2.2.1, Proposition 1 and Eq. (14) (lines 237–253), and its proof (lines 260–302, specifically lines 286 and 295–298).
- **Note**:
  1. Proposition 1 writes the spectral interpolation polynomial $P_N(\mu_i)$ and truncation tail $T_N(\mu_i)$ with half-grid cutoff $|k| > N/2$ (lines 265–267), and then bounds $(1 + k^2)^m k^4 \ge (1 + N^2)^m N^4$ in line 297. For $|k| > N/2$, one only has $|k| > N/2$, yielding the sharp truncation denominator $(1 + (N/2)^2)^m (N/2)^4$ (whereas $(1 + N^2)^m N^4$ holds for the full cutoff $|k| > N$).
  2. Line 286 states that *"For $N$ large enough, as $\mu_1, \mu_2$ are regular, the aliasing error is null"*, omitting $\|A_N(\mu_i)\|_{L^2}^2$ from the final bound in Eq. (14). Unless $\mu_i$ is band-limited to modes $|k| \le N/2$, the Poisson aliasing sum $(\hat{\mu}_i)_k - (\tilde{\mu}_i)_k = -\sum_{q \ne 0} (\hat{\mu}_i)_{k + qN}$ is nonzero (and $O(N^{-2m-4})$ for $R_i \in H^m$), and when $u_i$ is allowed to depend on $N$, the literal inequality Eq. (14) fails even for $C^\infty$ equilibria.
- **Compiling counterexample (`Papers/arxiv_2412_17076/SpectralConvergence.lean`)**:
  - `counterexampleParams`, `counterexampleU1`, `counterexampleU2`, `counterexample_equilibrium`, `counterexample_aliasingError_ne_zero`, and `counterexample_proposition1_violated` construct the $2\pi$-periodic classical equilibrium $u_1(x) = \cos(3x)$, $u_2(x) = 0$ of Eq. (1) with $L_x = \pi$, $d_1 = d_2 = 1$, $\eta = 9$, $a = b = C = H = d_{11} = d_{22} = d_{12} = 0$, $N = 4$, and $m = 0$. Here $-\Delta \mu_i(u_1, u_2) = R_i(u_1, u_2)$ (Eq. (13)) holds identically, yet $A_4(\mu_1) = \cos(x) \ne 0$ and $\|\mu_1 - P_4(\mu_1)\|_{L^2}^2 = 1 > \frac{81}{512} = \frac{\|R_1\|_{H^0}^2}{(1 + 4^2)^0 \cdot 4^4}$.
- **Formalization**:
  - `integral_norm_sq_sub_fourierInterp_eq_add` establishes the exact Parseval identity $\|\mu - P_N(\mu)\|_{L^2}^2 = \|A_N(\mu)\|_{L^2}^2 + \|T_M(\mu)\|_{L^2}^2$.
  - `integral_norm_sq_sub_fourierInterp_halfCutoff_le` and `integral_norm_sq_sub_fourierInterp_fullCutoff_le` prove the sharp truncation bounds with denominators $(1 + (N/2)^2)^m (N/2)^4$ (for cutoff $|k| > N/2$) and $(1 + N^2)^m N^4$ (for cutoff $|k| > N$) whenever $A_N(\mu) = 0$.

### 2. Notation in Floquet Multiplier Equation (Eq. (23))

- **Source location**: `spectral.tex` (`arXiv:2412.17076`), Section 3.2.2, Eq. (23) (lines 528–534).
- **Note**: Line 531 writes $\dot{X}_\mu = \mu X_\mu$ for an eigenvector $X_\mu$ of the monodromy matrix $M$ with Floquet multiplier $\mu$, whereas line 534 immediately states the discrete Poincaré return-map stability criterion $|\mu| < 1$ (since $M$ acts discretely over one period $T$, sending $X_\mu \mapsto M X_\mu = \mu X_\mu$, while the continuous-time Floquet exponent $\lambda$ satisfies $\mu = e^{\lambda T}$).
- **Formalization**: `IsFloquetMultiplier`, `IsFloquetMultiplier.iterate_apply` ($M^n v = \mu^n v$), and `IsFloquetMultiplier.tendsto_zero_iff` formalize the exact discrete monodromy action and prove $\|M^n v\| \to 0 \iff |\mu| < 1$ for $v \neq 0$.

## Source & Attribution

- **Title**: *Oscillating Turing patterns, chaos and strange attractors in a reaction-diffusion system augmented with self- and cross-diffusion terms*
- **Author(s)**: Benjamin Aymard
- **Copyright**: Copyright © 2024 Benjamin Aymard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.17076 (`arXiv:2412.17076`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, and counterexamples in this formalization are proved in Lean 4 on canonical `Mathlib` carriers (`AddCircle`, `fourier`, `fourierCoeff`, `MeasureTheory`, `Matrix`, `fderiv`, `HasDerivAt`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

- Every analytical and numerical-analysis theorem stated in `spectral.tex` (`arXiv:2412.17076`) is formalized.
- As noted in `## Formalization Notes`, Proposition 1 and Eq. (14) omit the nonzero collocation aliasing contribution and use a full-cutoff denominator $(1 + N^2)^m N^4$ under a half-grid truncation $|k| > N/2$; we formalize the exact Parseval aliasing-plus-truncation decomposition, sharp truncation error bounds for both cutoffs ($M = N$ and $M = N/2$), and a compiling counterexample on a classical periodic equilibrium.
- Empirical numerical simulation plots and continuation curves in Figures 1–5 (Section 3.1.3, Section 3.2.3, Section 4.2, and Section 4.3) are descriptive computational experiments rather than theorem statements; the underlying mathematical criteria (homogeneous steady-state bifurcation at $C^2 = 12/5$, Turing instability of $(0,0)$, Hopf spectral crossing, shooting phase condition, Floquet unit-circle trichotomy, and local/global phase-space attractor properties) are proved analytically.

## Module Overview

- `Papers/arxiv_2412_17076.lean` — Root module re-exporting all six component modules.
- `Papers/arxiv_2412_17076/Model.lean` — Two-species reaction-diffusion PDE system (Eq. (1)), chemical potentials (Eq. (5)), reaction terms (Eq. (4)), Table 1 parameter regimes (Section 3), BVAM linear-diffusion reduction, free energy functional (Eq. (3)), energy balance law (Eq. (2)), gradient-flow dissipation for $\eta = 0$, and non-vacuity witness `isPeriodicClassicalSolution_zero`.
- `Papers/arxiv_2412_17076/SpectralConvergence.lean` — Periodic Fourier series (Eqs. (6)–(11)), Fourier-space PDE differentiation (Eq. (12)), discrete collocation DFT and Poisson aliasing formula, periodic Sobolev $H^m$ norms, Parseval error decomposition, sharp truncation error bounds (Proposition 1, Eq. (14)), and the compiling counterexample `counterexample_proposition1_violated`.
- `Papers/arxiv_2412_17076/TimeIntegration.lean` — Classical four-stage fourth-order Runge–Kutta integrator (Eq. (15)), coupling to the Fourier-space ODE system (Eq. (12)), equilibrium preservation, fourth-order linear Taylor consistency, and Simpson quadrature exactness on cubic polynomials.
- `Papers/arxiv_2412_17076/Equilibria.lean` — Stationary and homogeneous equilibria (Eqs. (16)–(17)), uniqueness of $(0,0)$ for $|C| < \sqrt{12/5}$ (covering $C \in [-1.5, -0.5]$) and three-branch multiplicity for $|C| > \sqrt{12/5}$, linearized operator $L(\bar{u}_1, \bar{u}_2)$ (Eq. (18)), discrete Fourier Laplacian $\Delta_N = F_N^{-1} K F_N$, $2 \times 2$ Hurwitz stability, Turing instability of $(0,0)$ across all four Table 1 regimes, and the Hopf bifurcation spectral condition.
- `Papers/arxiv_2412_17076/FloquetStability.lean` — Autonomous flows and periodic orbits (Eq. (19)), phase-shift continuum invariance, phase-distance functional $\rho(\sigma)$ and shooting residual (Eqs. (20)–(21)), monodromy operator $M = D_x \phi^T(\bar{X}(0))$ (Eq. (22)) and finite-difference convergence, Floquet multiplier asymptotic stability (Eq. (23)), unit-circle codimension-1 bifurcation trichotomy (fold, period doubling, Neimark–Sacker), and Fourier peak normalization.
- `Papers/arxiv_2412_17076/Attractors.lean` — Local phase-space trajectory set $A(\tau, T)$ (Eq. (24)), global energy phase-space trajectory set $A_E(\tau, T)$ (Eq. (25)), normalized time parameterization onto $[0,1]$, spatial translation invariance of $A_E$, compactness, steady-state singleton reduction, periodic-orbit saturation, and energy balance constraints.
