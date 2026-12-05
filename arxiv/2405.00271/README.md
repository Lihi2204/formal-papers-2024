# Exact Solution of the Propagation of ON--OFF Signals by Dispersive Waves (`arXiv:2405.00271v1`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all analytical derivations, exact and approximate solutions, partial differential equations, boundary-layer asymptotics, and switching-pattern superpositions in Ken Yamamoto, *Exact solution of the propagation of ON--OFF signals by dispersive waves*, *Physica Scripta* 99, 065234 (2024) (`arXiv:2405.00271v1`, `arXiv:2405.00271v1`).

## Formalization Notes

All citations below refer to the compiled manuscript `manuscript.tex` (`arXiv:2405.00271v1`, published in *Physica Scripta* 99, 065234, 2024).

### 1. Missing Factor of $1/2$ in the Approximate Envelope Slope at $x = v_{\mathrm{g}} t$ (Section 4.2, line 373)

- **Source location**: Section 4.2, `manuscript.tex`, line 373.
- **Note**: Differentiating the approximate envelope
  $$\tilde{A}(x, t) = \frac{A}{\sqrt{2}}\sqrt{\left[C\!\left(\frac{2 D K t - x}{\sqrt{2 \pi D t}}\right) + \frac{1}{2}\right]^2 + \left[S\!\left(\frac{2 D K t - x}{\sqrt{2 \pi D t}}\right) + \frac{1}{2}\right]^2}$$
  (`manuscript.tex`, lines 328–329) with respect to $x$ at $x = v_{\mathrm{g}} t = 2 D K t$ is printed in line 373 as
  $$\frac{\partial \tilde{A}}{\partial x}(v_{\mathrm{g}} t, t) = -\frac{A}{\sqrt{2 \pi D t}}.$$
  Because $C(0) = S(0) = 0$, $C'(0) = 1$, and $S'(0) = 0$, the outer derivative of $z \mapsto \frac{A}{\sqrt{2}}\sqrt{(C(z) + \frac{1}{2})^2 + (S(z) + \frac{1}{2})^2}$ at $z = 0$ is $\frac{A}{\sqrt{2}} \cdot \frac{2 \cdot \frac{1}{2} \cdot 1}{2\sqrt{\frac{1}{4} + \frac{1}{4}}} = \frac{A}{2}$ rather than $A$. Multiplying by $\partial_x z_-(2 D K t, t) = -1/\sqrt{2 \pi D t}$ gives
  $$\frac{\partial \tilde{A}}{\partial x}(v_{\mathrm{g}} t, t) = -\frac{A}{2\sqrt{2 \pi D t}}.$$
  The qualitative $t^{-1/2}$ scaling conclusion in lines 375–376 is unaffected.
- **Formalization**:
  - Amended statement: `Papers.arxiv_2405_00271.hasDerivAt_approxEnvelope_groupVelocity_ray` and `Papers.arxiv_2405_00271.deriv_approxEnvelope_groupVelocity_ray` in `Papers/arxiv_2405_00271/EnvelopePropagation.lean`.
  - Counterexample at $(A, D, K, t) = (1, 1, 1, 1)$: `Papers.arxiv_2405_00271.manuscript_approxEnvelope_slope_ne_true_slope` in `Papers/arxiv_2405_00271/EnvelopePropagation.lean`.

### 2. Sign of the Integral Prefactor in Equation (Appendix C, lines 765–770)

- **Source location**: Appendix C, `manuscript.tex`, lines 765–770.
- **Note**: Starting from the general integral-form solution (`manuscript.tex`, line 137),
  $$u(x, t) = \frac{A}{2}\sin(\Omega t - K x) + \frac{A}{2}\sin(\Omega t + K x) - \frac{A}{\pi}\Omega\,\mathrm{p.v.}\int_0^\infty \frac{k}{k^2 - K^2}\frac{1}{\omega(k)}[\cos(\omega(k)t - k x) - \cos(\omega(k)t + k x)]\,dk \qquad (t \ge 0),$$
  applying partial fractions $\frac{k}{k^2 - K^2} = \frac{1}{2}\bigl(\frac{1}{k - K} + \frac{1}{k + K}\bigr)$ and evenness $\omega(-k) = \omega(k)$ preserves the overall minus sign in front of the integral:
  $$u(x, t) = \frac{A}{2}\sin(\Omega t - K x) + \frac{A}{2}\sin(\Omega t + K x) - \frac{A\Omega}{2\pi}\int_0^\infty \frac{1}{k\omega(k + K)}[\dots]\,dk - \frac{A\Omega}{2\pi}\int_0^\infty \frac{1}{k\omega(k - K)}[\dots]\,dk.$$
  Equation in lines 767–768 prints $+\frac{A\Omega}{2\pi}$ in front of both integrals instead of $-\frac{A\Omega}{2\pi}$.
- **Formalization**:
  - Amended statement and concrete Klein--Gordon instantiation: `Papers.arxiv_2405_00271.generalWave_eq_even_shift` and `Papers.arxiv_2405_00271.generalWave_kleinGordon_eq_even_shift` in `Papers/arxiv_2405_00271/GeneralApproximation.lean`.

### 3. Compensating Sign Reversal Between the Appendix C Quadratic-Taylor Integral (lines 786–790) and Equation (Section 5, lines 394–400)

- **Source location**: Appendix C, `manuscript.tex`, lines 786–790, compared with Section 5, lines 394–400.
- **Note**: Evaluating the improper trigonometric integral displayed in lines 787–788 via Oberhettinger's chirped Fourier sine transforms (`\label{eq:B1}`, lines 736–738) yields
  $$\frac{A}{\pi}\int_0^\infty \frac{1}{k}[\dots]\,dk = -\frac{A}{2}[C(z_-) + S(z_-)]\sin(\Omega t - K x) - \frac{A}{2}\sgn(\gamma)[C(z_-) - S(z_-)]\cos(\Omega t - K x) + \frac{A}{2}[C(z_+) + S(z_+)]\sin(\Omega t + K x) + \frac{A}{2}\sgn(\gamma)[C(z_+) - S(z_+)]\cos(\Omega t + K x).$$
  Adding $\frac{A}{2}\sin(\Omega t - K x) + \frac{A}{2}\sin(\Omega t + K x)$ with the printed $+$ sign in line 787 negates all four Fresnel terms relative to Equation (lines 395–398) and produces the unphysical nondispersive limit $\sin(\Omega t + K x)$ (ahead of the wavefront $x > c t$) as $\gamma \to 0$. Subtracting the integral (prefactor $-A/\pi$, compensating the sign flip in `\eqref{eqC1}`) recovers Equation verbatim, which satisfies $u(0, t) = A\sin(\Omega t)$ and converges to the physical nondispersive solution `\eqref{eq:solution_ck}` as $\gamma \to 0$.
- **Formalization**:
  - Amended statement and exact integral evaluation: `Papers.arxiv_2405_00271.approxWave`, `Papers.arxiv_2405_00271.improperTailIntegral_appendixC_taylor`, and `Papers.arxiv_2405_00271.approxWave_eq_sub_appendixC_taylor` in `Papers/arxiv_2405_00271/GeneralApproximation.lean`.
  - Counterexample comparing the printed $+$ prefactor against `approxWave` and `nondispersiveWave`: `Papers.arxiv_2405_00271.appendixC_literal_sign_negation` and `Papers.arxiv_2405_00271.appendixC_sign_discrepancy_at_boundary` in `Papers/arxiv_2405_00271/GeneralApproximation.lean`.

## Source & Attribution

- **Title**: *Exact solution of the propagation of ON--OFF signals by dispersive waves*
- **Author(s)**: Ken Yamamoto
- **Copyright**: Copyright © 2024 Ken Yamamoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.00271 (`arXiv:2405.00271v1`, `arXiv:2405.00271v1`); DOI: https://doi.org/10.1088/1402-4896/ad478b; Physica Scripta 99, 065234 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, integral identity, exact closed-form solution, differential-equation verification, asymptotic expansion, and superposition identity in Sections 1–7 and Appendices A–C of `manuscript.tex` (`arXiv:2405.00271v1`) is proved in Lean 4 under standard Lean axioms:

- **Sections 1–3 & Appendix A (`IntegralSolution.lean`)**: phase velocity $v_{\mathrm{p}} = \omega(k)/k$, group velocity $v_{\mathrm{g}} = d\omega/dk$, general mode-superposition ansatz, initial/boundary conditions, signed Dirichlet integral, Cauchy principal-value trigonometric identities, causal integral-form solution, and the closed-form nondispersive d'Alembert solution for $\omega(k) = c k$ together with classical and weak wave-equation verification.
- **Section 4.1 & Appendix B (`QuadraticWave.lean`)**: closed-form Euler--Fresnel solution for quadratic dispersion $\omega(k) = D k^2$, exact Cauchy principal-value derivation via Oberhettinger's chirped Fourier sine transforms, exact spatiotemporal partial derivatives, satisfaction of the uniform Euler--Bernoulli beam partial differential equation, $C^1$ regularity across $t = 0$, and fixed-$x$ large-$t$ sinusoidal asymptotics.
- **Section 4.2 (`EnvelopePropagation.lean`)**: quadratic velocity relation $v_{\mathrm{g}} = 2 v_{\mathrm{p}}$, group-velocity ray oscillation and $O(t^{-3/2})$ asymptotic expansion, finite-time carrier amplitude, approximate envelope $\tilde{A}(x, t)$ and phase $\tilde{\phi}(x, t)$, $t^{1/2}$ self-similar broadening, and exact spatial slope at $x = v_{\mathrm{g}} t$.
- **Section 5 & Appendix C (`GeneralApproximation.lean`)**: general quadratic-Taylor approximate solution, nondispersive limit $\gamma \to 0$, comparison with $\omega(k) = D k^2$, Klein--Gordon / Langmuir dispersion relation with its group velocity and second-order dispersion coefficient, and symmetric-shift reformulation.
- **Sections 6–7 (`SwitchingPatterns.lean`)**: ON-to-OFF switching solutions for general, nondispersive, and quadratic dispersion relations, approximate ON-to-OFF envelope, boundary slope $\partial_x u(0, t)$ and its $O(t^{-3/2})$ asymptotics, and finite-$n$-cycle switching wave packets $u_n(x, t) = u_\infty(x, t) - u_\infty(x, t - n T)$.

The illustrative finite-element numerical plots (Figures 1–9) and qualitative open-problem discussions (Section 8) are non-theorem prose and plots and are not formalized. Three minor algebraic factor/sign discrepancies in intermediate equations of `arXiv:2405.00271v1` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2405_00271.lean` — Top-level umbrella module exporting all five paper modules.
- `Papers/arxiv_2405_00271/IntegralSolution.lean` — Sections 1–3 and Appendix A.
- `Papers/arxiv_2405_00271/QuadraticWave.lean` — Section 4.1 and Appendix B.
- `Papers/arxiv_2405_00271/EnvelopePropagation.lean` — Section 4.1 velocities and Section 4.2.
- `Papers/arxiv_2405_00271/GeneralApproximation.lean` — Section 5 and Appendix C.
- `Papers/arxiv_2405_00271/SwitchingPatterns.lean` — Sections 6 and 7.
- Supporting reusable special-function and improper-integral foundations: `PaperLib.Analysis.SpecialFunctions.FresnelSineTransform` and `PaperLib.Analysis.SpecialFunctions.TrigPrincipalValue`.
