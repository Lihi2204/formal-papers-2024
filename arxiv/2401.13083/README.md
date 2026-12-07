# Generalized Models for Inflationary Preheating: Oscillations and Symmetries

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Leia Barrowes, Fred C. Adams, Anthony M. Bloch, John T. Giblin, Jr., and Scott Watson, *Generalized Models for Inflationary Preheating: Oscillations and Symmetries* (`arXiv:2401.13083v3`, *Phys. Rev. D* **110**, 123511 (2024)), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies were identified in `quartic.tex` (`arXiv:2401.13083v3`, *Phys. Rev. D* **110**, 123511 (2024)) during formalization and verified with counterexample theorems in [`QuarticCouplings.lean`](Papers/arxiv_2401_13083/QuarticCouplings.lean):

1. **Omitted factor of $4$ in the mixed-potential period and frequency expressions (`quartic.tex:651, 661`)**:
   - *Source statement*: Equation `(651)` writes $P = 4 t(\theta=\pi/2) = (1+\mu^2)^{-1/2} \int_0^{\pi/2} d\theta / [1 - k^2 \sin^2\theta]^{1/2} = 4\sqrt{2}\,k\,K(k)$, and equation `(661)` writes $\omega = 2\pi / P = 2\pi / (\sqrt{2}\,k\,K(k))$.
   - *Discrepancy*: Since $k^2 = 1 / (2(1+\mu^2))$, we have $4 (1+\mu^2)^{-1/2} = 4\sqrt{2}\,k$, so the middle expression in `(651)` omits a factor of $4$, and the denominator in `(661)` omits the same factor of $4$ (the subsequent expressions on lines `653` and `674` include the factor of $4$). Proved in `erratum_period_factor_four`.

2. **Quartic-dominated equation-of-state parameter value (`quartic.tex:752`)**:
   - *Source statement*: Line `752` states that at the start of reheating, when the quartic term in the potential dominates, $\langle w \rangle \approx 1/2$.
   - *Discrepancy*: Evaluating equation `(707)`, $\langle w \rangle = \lambda \langle \phi^4 \rangle / (4 m^2 \langle \phi^2 \rangle + 3 \lambda \langle \phi^4 \rangle)$, at $m = 0$ with $\lambda > 0$ and $\langle \phi^4 \rangle > 0$ yields $\langle w \rangle = 1/3$ (in agreement with line `367`), rather than $1/2$. Proved in `erratum_pure_quartic_eos_half`.

3. **Residual friction term in the physical-time rescaled mode equation (`quartic.tex:373`)**:
   - *Source statement*: Equation `(373)` writes $d^2 \tilde{\chi}_k / dt^2 + [k^2/a^2 + m_\chi^2 + 2\sigma \bar{\Phi}\phi_R(\omega t) - H^2 - \dot{H}]\tilde{\chi}_k = 0$ for $\tilde{\chi} = a\chi$ in physical time $t$.
   - *Discrepancy*: Substituting $\tilde{\chi} = a\chi$ into $\ddot{\chi} + 3H\dot{\chi} + \Omega^2 \chi = 0$ in physical time $t$ gives $\ddot{\tilde{\chi}} + H \dot{\tilde{\chi}} + (\Omega^2 - 2H^2 - \dot{H})\tilde{\chi} = 0$, leaving a nonzero residual $-H a \dot{\chi} = H^2 \tilde{\chi} - H \dot{\tilde{\chi}}$ when $H \ne 0$ (the first-derivative term cancels instead in conformal time $d\eta = dt/a$ or for the rescaling $a^{3/2}\chi$). Proved with an explicit radiation-dominated witness $a(t) = \sqrt{t}$, $\chi(t) = t$ at $t = 1$ in `erratum_physical_time_canonical_field`.

4. **Diagonal fluctuation mass term for the inflaton perturbation (`quartic.tex:337`)**:
   - *Source statement*: Equation `(337)` writes $\delta\ddot{\phi}_k + [k_\phi^2 + m_\phi^2 + 3\lambda \phi^2 + 2\sigma \chi \phi]\delta\phi_k = 0$.
   - *Discrepancy*: For the potential $V(\phi, \chi) = \frac{1}{4}\lambda\phi^4 + \frac{1}{2}m_\chi^2 \chi^2 + \sigma\phi\chi^2$ (`quartic.tex:285`), the diagonal second derivative is $\partial_\phi^2 V = 3\lambda\phi^2$ (while $\partial_\phi \partial_\chi V = 2\sigma\chi$ couples $\delta\phi_k$ off-diagonally to $\delta\chi_k$ without a factor of $\phi$). Proved in `erratum_fluctuation_eom_second_variation`.

5. **Overall sign of the non-resonant forced oscillator particular solution (`quartic.tex:1025, 1033`)**:
   - *Source statement*: Equation `(1025)` writes $\ddot{\chi}_k + (k^2 + m_\chi^2)\chi_k = -g_1 \bar{\Phi}^3 \phi_R^3$, while equation `(1033)` writes the particular solution ${\chi_k}_p$ with a positive prefactor $+g_1 \bar{\Phi}^3$ multiplying $\cos(n\omega t)/(k^2 + m_\chi^2 - n^2\omega^2)$.
   - *Discrepancy*: Since $(\frac{d^2}{dt^2} + \Omega_0^2)\cos(n\omega t) = (\Omega_0^2 - n^2\omega^2)\cos(n\omega t)$, matching the right-hand side $-g_1 \bar{\Phi}^3 \phi_R^3$ requires the negated prefactor $-g_1 \bar{\Phi}^3$. Proved in `erratum_first_quartic_particular_sign`.

6. **Sign of the initial quarter-period velocity in the energy integral (`quartic.tex:856`)**:
   - *Source statement*: Equation `(856)` writes $\sqrt{2}\,\dot{\phi} = [1 - \phi^4]^{1/2}$ with a positive sign for the trajectory starting at $\phi(0) = 1$, $\dot{\phi}(0) = 0$.
   - *Discrepancy*: Since $\ddot{\phi}(0) = -\phi(0)^3 = -1 < 0$, the velocity $\dot{\phi}(t)$ is strictly negative on the first quarter-period $0 < t < P/4$, so $\sqrt{2}\,\dot{\phi} = -[1 - \phi^4]^{1/2}$ on $(0, P/4)$. Proved at $t = P/8$ in `erratum_initial_quarter_period_sign`.

7. **Scale-factor exponent of the physical growth-to-Hubble ratio (`quartic.tex:979`)**:
   - *Source statement*: Line `979` states that $\gamma / H \sim a^{5/2}$ in the pure quartic potential when $\gamma \sim \sqrt{q}$, $q \propto a$, and $H \propto a^{-2}$.
   - *Discrepancy*: The dimensionless Floquet exponent per oscillation cycle $\gamma_{\mathrm{osc}} = \gamma_{\mathrm{phys}}/\omega \sim \sqrt{q} \sim a^{1/2}$ scales with $a^{1/2}$, whereas the physical growth rate per unit cosmic time is $\gamma_{\mathrm{phys}} = \omega \gamma_{\mathrm{osc}} \sim a^{-1} a^{1/2} = a^{-1/2}$, giving the dimensionless ratio $\gamma_{\mathrm{phys}}/H \sim a^{-1/2}/a^{-2} = a^{3/2}$ (while $\gamma_{\mathrm{osc}}/H$ scales as $a^{5/2}$). Proved in `MixedCosmology.quarticPhysicalGrowthDivHubble` and `erratum_growth_hubble_exponent`.

8. **Function symbol typo in function-definition prose (`quartic.tex:721`)**:
   - *Source statement*: Line `721` refers to the functions $f_2(\epsilon)$ and $f_4(\epsilon)$ defined in equations `(713)` and `(719)` as "$f_1$ and $f_2$".
   - *Discrepancy*: Purely typographical naming slip in prose; equations `(713)` and `(719)` define $f_2(\epsilon)$ and $f_4(\epsilon)$, formalized as `trialAvgCoeff2` and `trialAvgCoeff4` in [`MixedCosmology.lean`](Papers/arxiv_2401_13083/MixedCosmology.lean).

## Source & Attribution

- **Title**: *Generalized Models for Inflationary Preheating: Oscillations and Symmetries*
- **Author(s)**: Leia Barrowes, Fred C. Adams, Anthony M. Bloch, John T. Giblin,, Scott Watson
- **Copyright**: Copyright © 2024 Leia Barrowes, Fred C. Adams, Anthony M. Bloch, John T. Giblin,, Scott Watson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13083 (`arXiv:2401.13083v3`); DOI: https://doi.org/10.1103/PhysRevD.110.123511; Phys. Rev. D 110, 123511 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.Analysis.ODE.Floquet`, `PaperLib.Analysis.ODE.Wronskian`, `PaperLib.Analysis.ODE.HarmonicOscillator`, and `PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral`). The formalization covers all analytical mathematical definitions, identities, approximations, and dynamical derivations in `quartic.tex` (while numerical grid simulations and plotted stability charts in Section VI are represented via their underlying differential equations, coercivity bounds, and Floquet stability criteria):

1. **Nonlinear Inflaton Oscillations & Variational Approximation (Section III.A, Section V, Appendix A)**:
   - Scaling equivalence reducing $\ddot{\phi} + m^2 \phi + \lambda \phi^3 = 0$ with $\phi(0) = \bar{\Phi}, \dot{\phi}(0) = 0$ to the dimensionless equation $\ddot{\phi}_R + \mu^2 \phi_R + \phi_R^3 = 0$ with $\mu = m / (\sqrt{\lambda}\bar{\Phi})$, energy conservation, and invariant phase-space bounds $|\phi_R(t)| \le 1$, $|\dot{\phi}_R(t)| \le \sqrt{\mu^2 + 1}$.
   - Exact Jacobi elliptic cosine solution $\phi_R(t) = \mathrm{cn}(\sqrt{1 + \mu^2}\,t, k)$ with modulus $k = 1/\sqrt{2(1+\mu^2)}$, global uniqueness via Picard–Lindelöf uniqueness on the invariant strip, period $P(\mu) = 4\sqrt{2}\,k\,K(k) = 4\,K(k)/\sqrt{1+\mu^2}$, time-reversal midpoint symmetry, Gauss AGM representation, and rigorous enclosure $0.84720 < \tilde{\omega} < 0.84723$ for the pure-quartic dimensionless frequency.
   - Trigonometric quadrature substitution, leading-order Padé frequency formula $\omega = (m^2 + \lambda \bar{\Phi}^2)^{3/2} / (m^2 + \frac{9}{8}\lambda \bar{\Phi}^2)$, exact polynomial evaluation of the trial action $S(\omega, \epsilon)$ for $\phi_R(\theta) = \cos\theta (1 - \epsilon\sin^2\theta)$, and existence, uniqueness, strict global minimality on $[0, 1]$, and enclosure $0.1703 < \epsilon_* < 0.1705$ of the optimal variational parameter.
2. **Parametric Resonance & Symmetric Hill Transfer Matrices (Section III.B, Section IV)**:
   - Rescaling of the trilinear reheating mode equation $\ddot{\chi}_k + [k^2 + m_\chi^2 + 2\sigma \bar{\Phi} \phi_R(\omega t)]\chi_k = 0$ via $\tau = \omega t / 2$ to Hill's equation, radiation-dominated expanding trajectories $(A(a), q(a))$, strict growth of $q(a)$, and exact evaluation of the cycle count integral $N_{\mathrm{osc}}(a) = \frac{\tilde{\omega}\sqrt{3}}{\sqrt{8\pi}}\frac{M_{\mathrm{pl}}}{\bar{\Phi}_0}(a - 1)$.
   - Principal fundamental matrix via Dyson series, unimodularity $\det \mathbb{M} = 1$, $N$-cycle transfer recursion, general midpoint-symmetry theorem $u_1(T) = \dot{u}_2(T)$ when $\Omega^2(T - \tau) = \Omega^2(\tau)$ (verified for both the exact Jacobi `cn` forcing and the variational trial forcing), symmetric matrix entry $(h^2 - 1)/g$, Floquet boundedness for $|h| < 1$, and asymptotic exponential growth rate $\gamma = \frac{1}{T}\log(|h| + \sqrt{h^2 - 1})$ for $|h| > 1$.
3. **Mixed Quadratic–Quartic Cosmology & Growth-to-Expansion Scaling (Section V, Appendix B)**:
   - Cycle-averaged dynamical virial theorem $\langle \dot{\phi}^2 \rangle = \langle m^2 \phi^2 + \lambda \phi^4 \rangle$ and equation-of-state identity $\langle w \rangle = \lambda \langle \phi^4 \rangle / (4 m^2 \langle \phi^2 \rangle + 3 \lambda \langle \phi^4 \rangle) \in [0, 1/3]$.
   - Exact cycle moments $f_2(\epsilon)$ and $f_4(\epsilon)$ of the variational profile and uniform ratio bounds $0.73 < f_4(\epsilon)/f_2(\epsilon) \le 0.75$ for $\epsilon \in [0, 0.19]$.
   - Exact separation-of-variables solution $y(a)\sqrt{1 + u_0 y(a)} = \sqrt{1 + u_0}\,a^{-3}$ of the averaged continuity-Friedmann ODE, existence, uniqueness, strict decrease, late-time $a^{-3/2}$ and early-time $a^{-1}$ amplitude scaling, turnaround of the mixed Hill parameter $q(a)$ (increasing at large amplitude $\lambda\bar{\Phi}^2 > 2m^2$ and decaying to $0$ as $\bar{\Phi} \to 0$), and growth-to-Hubble scaling exponents.
4. **Quartic Couplings & Coercivity Analysis (Section VI, Appendix C)**:
   - Unboundedness below of the pure trilinear potential ($\lambda_\chi = 0, \sigma \ne 0$) versus global quartic coercivity and boundedness below when $\lambda > 0, \lambda_\chi > 0, m_\chi \ge 0$.
   - Exact $\mathcal{O}(\epsilon^2)$ harmonic expansion of $\phi_R^3$, bounded non-resonant particular solution and unbounded linearly growing resonant solution for the $g_1 \phi^3 \chi$ coupling, Hill equation reduction and conformal invariance of $(A, q)$ for $g_2 \phi^2 \chi^2$ when $m = m_\chi = 0$, and effective frequency structure for $g_3 \phi \chi^3$.

## Module Map

- [`Papers/arxiv-2401.13083.lean`](Papers/arxiv_2401_13083/): Root umbrella importing all four modules.
- [`InflatonOscillator.lean`](Papers/arxiv_2401_13083/InflatonOscillator.lean): Section III.A, Section V frequency/period formulas, and Appendix A nonlinear oscillator analysis.
- [`HillParametricResonance.lean`](Papers/arxiv_2401_13083/HillParametricResonance.lean): Section III.B and Section IV Hill equation reduction and symmetric Floquet transfer theory.
- [`MixedCosmology.lean`](Papers/arxiv_2401_13083/MixedCosmology.lean): Section V virial equation of state, continuity-Friedmann scaling, trajectory turnaround, and Appendix B $\gamma/H$ scaling.
- [`QuarticCouplings.lean`](Papers/arxiv_2401_13083/QuarticCouplings.lean): Section VI potential coercivity, Appendix C quartic coupling analyses, and source statement discrepancy proofs.
- `## Formalization Notes`: Notes on minor algebraic and typographical discrepancies in the source preprint.
